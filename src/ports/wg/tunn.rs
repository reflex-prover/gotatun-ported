// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.
//
// This file incorporates work covered by the following copyright and
// permission notice:
//
//   Copyright (c) Mullvad VPN AB. All rights reserved.
//   Copyright (c) 2019 Cloudflare, Inc. All rights reserved.
//
// SPDX-License-Identifier: MPL-2.0
//! `Tunn`: one end of a tunnel, over its handshakes, sessions, timers and waiting packets (upstream's `lib.rs`).
use std::collections::VecDeque;
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::messages::*;
use crate::protocol::WireGuard::safety::{inv, step};
use crate::protocol::WireGuard::state::{self as model, *};
use super::bytes::{next_multiple_of_16, replace};
use super::errors::{why, WireGuardError};
use super::handshake::{round_trip, tried_then, Handshake, HandshakeState};
use super::host::{horizon, only_looked, Host, Rng};
use super::index_table::{Index, IndexTable, Page};
use super::journal::*;
use super::lock::Turn;
use super::notes::{self, *};
use super::packet::*;
use super::psk::PresharedKey;
use super::ring::{self, held, in_turn, index_in, vacant};
use super::session::{self, Session};
use super::time::Duration;
use super::timers::*;
use super::x25519;

verus! {

// [port, T14]
pub(super) const MAX_QUEUE_DEPTH: usize = 256;
/// number of sessions in the ring, better keep a PoT.
pub(super) const N_SESSIONS: usize = 8;

/// Result of processing a WireGuard packet through the [`Tunn`].
// [port, T2] [port, T14]
pub enum TunnResult {
    /// Operation completed successfully with no further action needed.
    Done,
    /// An error occurred during processing.
    Err(WireGuardError),
    /// A packet should be written to the network (UDP).
    WriteToNetwork(WgKind),
    /// A decrypted packet should be written to the tunnel (TUN).
    WriteToTunnel(Packet),
}

/// Tunnel represents a point-to-point WireGuard connection.
// [port, T2] [port, T6] [port, T11] [port, T13] [port, T14]
pub struct Tunn<R: Rng> {
    /// The handshake currently in progress.
    pub handshake: Handshake<R>,
    /// The [`N_SESSIONS`] most recent sessions.
    pub sessions: [Option<Session<R>>; 8],
    /// Index of the most recently used session.
    pub current: usize,
    /// Counter for slot selection when inserting new sessions.
    /// Used to find the next index in `sessions` with `session_counter % N_SESSIONS`.
    pub session_counter: usize,
    /// Queue to store blocked packets.
    pub packet_queue: VecDeque<Packet>,

    /// Keeps tabs on the expiring timers.
    pub timers: Timers,
    pub tx_bytes: usize,
    pub rx_bytes: usize,
    /// RNG used for handshake retry jitter.
    pub jitter_rng: R,
    /// Ghost: what this tunnel did.
    pub journal: Journal,
    /// Ghost: whether the thread in a call on this tunnel holds the lock of the table of indices.
    pub turn: Tracked<Turn>,
}

// ---- what an operation did ----

/// The ephemeral keys that the actions used, in order.
pub open spec fn secrets(es: Seq<Event>) -> Seq<Bytes>
    decreases es.len(),
{
    if es.len() == 0 { seq![] } else {
        match es.last() {
            Event::Initiate { index, secret, reading, lost } => secrets(es.drop_last()).push(secret),
            Event::Respond { m, index, secret, lost, gone } => secrets(es.drop_last()).push(secret),
            _ => secrets(es.drop_last()),
        }
    }
}

/// Ephemeral draws equal the action sequence. Readings lie in the call interval.
/// The total steady reads for the call are at most twice its action count. No wall reads.
pub open spec fn fed<H: Host>(es: Seq<Event>, before: H, after: H) -> bool {
    &&& before.clock() <= after.clock() && after.looks() <= before.looks() + 2 * es.len()
    &&& after.drawn() == before.drawn() + secrets(es) && after.dates() == before.dates()
    &&& forall|k: int| 0 <= k < es.len() ==> (reading_of(#[trigger] es[k]) matches Some(r) ==> before.clock() <= r <= after.clock())
    &&& forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k] is Initiate ==> es[k]->Initiate_reading < horizon())
}

/// `r` is what the action hands out.
pub open spec fn sends(s: State, e: Event, r: Option<WgKind>) -> bool { r matches Some(p) && outputs(s, e) == seq![Msg::Net(p@)] }

/// A handshake was begun, after the timers were started again if they had given up.
pub open spec fn initiates(s: State, es: Seq<Event>, r: Option<WgKind>) -> bool {
    let n = if s.gave_up { 1int } else { 0 };
    &&& es.len() == n + 1 && (s.gave_up ==> es[0] is Restart)
    &&& es[n] is Initiate && sends(run(s, es.take(n)), es[n], r)
}

/// A handshake was begun, unless one is under way.
pub open spec fn asks(s: State, es: Seq<Event>, r: Option<WgKind>) -> bool {
    if s.trying is Some { es.len() == 0 && r is None } else { initiates(s, es, r) }
}

/// The packet was sent if there is a session to send it under; if not, it waits, and a handshake is under way.
pub open spec fn sent_or_waits(s: State, from: From, es: Seq<Event>, r: Option<WgKind>) -> bool {
    if can_send(s) { es == seq![Event::Send { from }] && sends(s, es[0], r) } else {
        es.len() > 0 && es[0] == (Event::Wait { from }) && asks(advance(s, es[0]), es.skip(1), r)
    }
}

/// The timers ran. If they gave up, the caller learns it; if not, they may have sent a handshake or an empty packet.
pub open spec fn timers_ran(s: State, es: Seq<Event>, r: Result<Option<WgKind>, WireGuardError>) -> bool {
    &&& es.len() > 0 && es[0] is Clock
    &&& {
        let t = advance(s, es[0]);
        if t.gave_up {
            r == Err::<Option<WgKind>, WireGuardError>(WireGuardError::ConnectionExpired) && if s.gave_up { es.len() == 1 } else { es.len() == 2 && es[1] is Restart }
        } else {
            r matches Ok(p) && (es.len() == 1 && p is None || initiates(t, es.skip(1), p) || sent_or_waits(t, From::Timer, es.skip(1), p))
        }
    }
}

/// The action that takes the message `w`.
pub open spec fn takes(w: Wire, e: Event) -> bool {
    match e {
        Event::Respond { m, index, secret, lost, gone } => w == Wire::Initiation(m),
        Event::Complete { m, gone } => w == Wire::Response(m),
        Event::Cookie { m } => w == Wire::CookieReply(m),
        Event::Deliver { m } => w == Wire::Data(m),
        _ => false,
    }
}

/// What the caller gets.
pub open spec fn given(r: TunnResult) -> Seq<Msg> {
    match r {
        TunnResult::Done => seq![],
        TunnResult::Err(e) => match why(e) { Some(y) => seq![Msg::Refused(y)], None => seq![] },
        TunnResult::WriteToNetwork(p) => seq![Msg::Net(p@)],
        TunnResult::WriteToTunnel(p) => seq![Msg::Tun(p@)],
    }
}

/// The message was taken, or refused with the reason that the model gives.
pub open spec fn took(s: State, w: Wire, es: Seq<Event>, r: TunnResult) -> bool {
    &&& es.len() == 1 && given(r) == outputs(s, es[0])
    &&& if objection(s, w) is Some { es[0] == (Event::Refuse { m: w }) && r is Err } else { takes(w, es[0]) && !(r is Err) }
}

pub open spec fn octets(q: Seq<Packet>) -> Seq<Bytes> { q.map_values(|p: Packet| p@) }

proof fn octets_push(q: Seq<Packet>, p: Packet)
    ensures octets(q.push(p)) == octets(q).push(p@),
{
    assert(octets(q.push(p)) =~= octets(q).push(p@));
}

proof fn octets_first(q: Seq<Packet>)
    requires q.len() > 0,
    ensures octets(q)[0] == q[0]@, octets(q.skip(1)) == octets(q).skip(1), octets(q).len() == q.len(),
{
    assert(octets(q.skip(1)) =~= octets(q).skip(1));
}

pub open spec fn secret_of(e: Event) -> Seq<Bytes> {
    match e {
        Event::Initiate { index, secret, reading, lost } => seq![secret],
        Event::Respond { m, index, secret, lost, gone } => seq![secret],
        _ => seq![],
    }
}

pub proof fn fed_one<H: Host>(e: Event, h0: H, h1: H)
    requires
        e is Initiate ==> e->Initiate_reading < horizon(),
        h0.clock() <= h1.clock(), h1.looks() <= h0.looks() + 2, h1.dates() == h0.dates(), h1.drawn() =~= h0.drawn() + secret_of(e), reading_of(e) matches Some(r) ==> h0.clock() <= r <= h1.clock(),
    ensures fed(seq![e], h0, h1),
{
    let es = seq![e];
    assert(es.drop_last() =~= seq![]);
    reveal_with_fuel(secrets, 2);
    assert(secrets(es) =~= secret_of(e));
}

pub proof fn fed_nothing<H: Host>(h0: H, h1: H)
    requires only_looked(h0, h1, 0),
    ensures fed(seq![], h0, h1),
{
    assert(h0.drawn() + secrets(seq![]) =~= h0.drawn());
}

proof fn secrets_more(a: Seq<Event>, b: Seq<Event>)
    ensures secrets(a + b) == secrets(a) + secrets(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(secrets(a) + secrets(b) =~= secrets(a));
    } else {
        secrets_more(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(secrets(a + b) =~= secrets(a) + secrets(b));
    }
}

/// The clock goes on.
pub proof fn fed_later<H: Host>(es: Seq<Event>, h0: H, h1: H)
    requires fed(es, h0, h1),
    ensures h0.clock() <= h1.clock(),
{
}

pub proof fn fed_more<H: Host>(a: Seq<Event>, b: Seq<Event>, h0: H, h1: H, h2: H)
    requires fed(a, h0, h1), fed(b, h1, h2),
    ensures fed(a + b, h0, h2),
{
    secrets_more(a, b);
    assert(h2.drawn() =~= h0.drawn() + secrets(a + b));
    assert forall|k: int| 0 <= k < (a + b).len() implies (reading_of(#[trigger] (a + b)[k]) matches Some(r) ==> h0.clock() <= r <= h2.clock()) by {
        if k < a.len() { assert((a + b)[k] == a[k]); } else { assert((a + b)[k] == b[k - a.len()]); }
    }
    assert forall|k: int| 0 <= k < (a + b).len() && #[trigger] (a + b)[k] is Initiate implies (a + b)[k]->Initiate_reading < horizon() by {
        if k < a.len() { assert((a + b)[k] == a[k]); } else { assert((a + b)[k] == b[k - a.len()]); }
    }
}

/// The state when the timers have set the clock and dropped the old sessions.
pub open spec fn at_clock(s: State, reading: nat) -> State { drop_old(State { seen: reading, ..s }, elapsed(reading, s.zero, s.clock)) }

/// The state when they have dropped an old cookie too.
pub open spec fn at_cookie(t: State) -> State { if t.cookie is Some && t.clock - t.cookie_at >= cookie_age() { State { cookie: None, ..t } } else { t } }

/// The clock is read, and then either all is over or `es` follow.
proof fn timers_went(s: State, e: Event, es: Seq<Event>, r: Result<Option<WgKind>, WireGuardError>)
    requires
        e is Clock,
        if advance(s, e).gave_up {
            r == Err::<Option<WgKind>, WireGuardError>(WireGuardError::ConnectionExpired) && if s.gave_up { es.len() == 0 } else { es.len() == 1 && es[0] is Restart }
        } else {
            r matches Ok(p) && (es.len() == 0 && p is None || initiates(advance(s, e), es, p) || sent_or_waits(advance(s, e), From::Timer, es, p))
        },
    ensures timers_ran(s, seq![e] + es, r),
{
    hide(advance);
    assert((seq![e] + es).skip(1) =~= es);
}

/// `t1` came from `t0`, and `t2` from `t1`.
#[verifier::spinoff_prover]
pub proof fn then<R: Rng, H: Host>(t0: Tunn<R>, t1: Tunn<R>, t2: Tunn<R>, h0: H, h1: H, h2: H)
    requires t1.ran(t0, h0, h1), t2.ran(t1, h1, h2), t1.handshake.state == t0.handshake.state, t1.handshake.previous == t0.handshake.previous,
        t1.done(t0).len() == 0 || !(t1.done(t0).last() is Initiate),
    ensures t2.ran(t0, h0, h2), t2.done(t0) == t1.done(t0) + t2.done(t1), t1.s() == run(t0.s(), t1.done(t0)),
{
    hide(Journal::did);
    hide(Journal::since);
    hide(fed);
    hide(run);
    hide(legal);
    hide(outs);
    did_more(t0.journal, t1.journal, t2.journal, t1.done(t0), t2.done(t1));
    fed_more(t1.done(t0), t2.done(t1), h0, h1, h2);
    tried_then(t0.handshake, t1.handshake, t2.handshake, h2.clock(), t1.done(t0), t2.done(t1));
}

/// How `update_timers` ends: the clock at `h1`, the rest up to `h2`.
#[verifier::spinoff_prover]
pub proof fn timers_end<R: Rng, H: Host>(t0: Tunn<R>, t1: Tunn<R>, t2: Tunn<R>, h0: H, h1: H, h2: H, e: Event, es: Seq<Event>, r: Result<Option<WgKind>, WireGuardError>)
    requires
        e is Clock, t1.journal.did(t0.journal, seq![e]), t1.s() == advance(t0.s(), e), fed(seq![e], h0, h1),
        t2.journal.did(t1.journal, es), fed(es, h1, h2), t2.ready(h2), t2.handshake.index_table.id() == t0.handshake.index_table.id(),
        t2.settings() == t0.settings(), t1.handshake.state == t0.handshake.state, t1.handshake.previous == t0.handshake.previous,
        t2.handshake.tried(t1.handshake, h2.clock(), es),
        if t1.s().gave_up {
            r == Err::<Option<WgKind>, WireGuardError>(WireGuardError::ConnectionExpired) && if t0.s().gave_up { es.len() == 0 } else { es.len() == 1 && es[0] is Restart }
        } else {
            r matches Ok(p) && (es.len() == 0 && p is None || initiates(t1.s(), es, p) || sent_or_waits(t1.s(), From::Timer, es, p))
        },
    ensures t2.ran(t0, h0, h2), timers_ran(t0.s(), t2.done(t0), r),
{
    hide(Journal::did);
    hide(Journal::since);
    hide(fed);
    hide(initiates);
    hide(sent_or_waits);
    hide(timers_ran);
    hide(Tunn::ok);
    hide(advance);
    hide(run);
    hide(legal);
    hide(outs);
    did_more(t0.journal, t1.journal, t2.journal, seq![e], es);
    fed_more(seq![e], es, h0, h1, h2);
    tried_then(t0.handshake, t1.handshake, t2.handshake, h2.clock(), seq![e], es);
    timers_went(t0.s(), e, es, r);
}

/// An initiation went out, after a restart if the handshake was given up.
#[verifier::spinoff_prover]
proof fn initiated_after<R: Rng, H: Host>(t0: Tunn<R>, t1: Tunn<R>, t2: Tunn<R>, h0: H, h1: H, h2: H, e: Event, p: WgHandshakeInit)
    requires
        t1.ran(t0, h0, h1), t1.handshake == t0.handshake, if t0.s().gave_up { t1.done(t0).len() == 1 && t1.done(t0)[0] is Restart } else { t1.done(t0).len() == 0 },
        t2.ran(t1, h1, h2), t2.done(t1) == seq![e], e is Initiate, outputs(t1.s(), e) == seq![Msg::Net(Wire::Initiation(p@))],
    ensures t2.ran(t0, h0, h2), initiates(t0.s(), t2.done(t0), Some(WgKind::HandshakeInit(p))),
{
    hide(Journal::did);
    hide(Journal::since);
    hide(fed);
    hide(run);
    hide(legal);
    hide(outs);
    hide(outputs);
    then(t0, t1, t2, h0, h1, h2);
    let (es, n) = (t2.done(t0), t1.done(t0).len() as int);
    assert(es.take(n) =~= t1.done(t0));
    assert(es[n] == e);
}

/// What the caller chose for a tunnel: the interval of the keepalive, the timers' tuning, and the preshared key.
// [port, T11]
pub ghost struct Settings { pub every: Option<Duration>, pub params: TimerParams, pub shared: Option<PresharedKey> }

impl<R: Rng> Tunn<R> {
    pub open spec fn settings(&self) -> Settings {
        Settings { every: self.timers.persistent_keepalive, params: self.timers.params, shared: self.handshake.params.preshared_key }
    }

    /// The state the log leads to.
    pub open spec fn s(&self) -> State { self.journal.state() }

    /// The same state, field by field, with its source.
    pub open spec fn state(&self) -> State {
        State {
            open: true, // [code]
            id: self.handshake.id(), // [code]
            wall: self.handshake.stamper.duration_at_start as nat, // [code]
            steady: self.handshake.stamper.instant_at_start.t as nat, // [code]
            zero: self.timers.time_started.t as nat, // [code]
            clock: self.timers.at(TimeCurrent), // [code]
            seen: self.s().seen, // [replay]
            latest: self.handshake.latest(), // [code]
            pending: self.handshake.pending(), // [code]
            trying: self.handshake.trying(), // [code]
            began: self.timers.at(TimeLastHandshakeStarted), // [code]
            sessions: self.s().sessions, // [replay]
            current: index_in(self.sessions@, self.current as int % 8), // [code]
            made: self.s().made, // [replay]
            established: self.timers.at(TimeSessionEstablished), // [code]
            gave_up: self.handshake.state is Expired, // [code]
            asked: self.handshake.cookies.asked(), // [code]
            cookie: self.handshake.cookies.cookie(), // [code]
            cookie_at: self.timers.at(TimeCookieReceived), // [code]
            waiting: octets(self.packet_queue@), // [code]
            past: self.s().past, // [replay]
        }
    }

    /// How the code stands to the log.
    /// - `seen`: when: always; relation: at most the last reading of the host's clock (`ready`).
    /// - `sessions`: when: always; relation: the slots hold these sessions, each once, and `session_timers` says when each was made (`held`);
    ///   `session_counter` goes round the slots, so that the older ones come first (`in_turn`).
    /// - `made`: when: always; relation: `session_counter` went one or two on for each (`searches`), and `in_turn` bounds how long ago each was made.
    /// - `past`: when: always; relation: none in the code; it is what the properties speak of.
    pub open spec fn state_match(&self) -> bool {
        &&& self.s() == self.state()
        &&& self.ring_ok(self.s().sessions) && self.turn_ok(self.s().sessions, self.s().made)
    }

    pub open spec fn ring_ok(&self, m: Map<u32, model::Session>) -> bool {
        held(self.sessions@, self.timers.session_timers@, self.handshake.index_table.id(), m)
    }

    pub open spec fn turn_ok(&self, m: Map<u32, model::Session>, made: nat) -> bool {
        in_turn(self.sessions@, m, self.session_counter as int % 8, made) && ring::searches(self.session_counter, made)
    }

    /// The counters of octets hold what the log says that went out and came in, and the timers no time but those that the tunnel's clock has shown.
    pub open spec fn notes_ok(&self) -> bool {
        counted(self.tx_bytes, self.rx_bytes, self.journal.events(), self.journal.sent@@) && times_of(self.timers, shown_times(self.journal.events()))
    }

    /// Every session's index is one of the table's.
    pub open spec fn indices_ok(&self) -> bool {
        !self.turn@.holds() && forall|i: int| 0 <= i < 8 ==> ((#[trigger] self.sessions@[i]) matches Some(x) ==>
            x.receiving_index.wf() && x.receiving_index.table.id() == self.handshake.index_table.id())
    }

    /// What the code needs of its own fields.
    pub open spec fn wf(&self) -> bool {
        &&& self.handshake.wf() && self.timers.wf() && self.current < 8
        // between the calls nobody waits for this tunnel's thread, and its page is of the table's book
        &&& !self.turn@.holds() && self.journal.page@.id() == self.handshake.index_table.id().book
        &&& forall|i: int| 0 <= i < self.packet_queue@.len() ==> (#[trigger] self.packet_queue@[i])@.len() <= 0xffff
    }

    pub open spec fn ok(&self) -> bool { self.journal.inv() && self.wf() && self.state_match() && self.notes_ok() }

    /// The clock of this host continues the one this tunnel has read.
    pub open spec fn ready<H: Host>(&self, host: H) -> bool { self.ok() && self.s().seen <= host.clock() && self.handshake.timely(host.clock()) }

    /// No session was made, so the search for a place is where it was, and so is the time that the last answer took.
    pub open spec fn stays(&self, old: Tunn<R>) -> bool { self.session_counter == old.session_counter && self.handshake.last_rtt == old.handshake.last_rtt }

    /// Only a new session moves the search on, and only an answer of the peer, at `now`, says how long it took.
    pub open spec fn moves_on(&self, old: Tunn<R>, e: Event, now: nat) -> bool {
        &&& self.session_counter == if e is Respond || e is Complete { ring::searched(old.session_counter, old.current) } else { old.session_counter }
        &&& self.handshake.last_rtt == match e {
            Event::Complete { m, gone } => Some(round_trip(old.handshake.sent_at(m.receiver), now)),
            _ => old.handshake.last_rtt,
        }
    }

    /// The actions recorded since `old`.
    pub open spec fn done(&self, old: Tunn<R>) -> Seq<Event> { self.journal.since(old.journal) }

    /// It went from `old` by actions that the model allows, on what the host gave between `h0` and `h1`; the caller's settings stay.
    pub open spec fn ran<H: Host>(&self, old: Tunn<R>, h0: H, h1: H) -> bool { self.went(old, h0, h1) && self.settings() == old.settings() }

    pub open spec fn went<H: Host>(&self, old: Tunn<R>, h0: H, h1: H) -> bool {
        &&& self.journal.did(old.journal, self.done(old))
        &&& fed(self.done(old), h0, h1)
        &&& self.handshake.index_table.id() == old.handshake.index_table.id() && self.handshake.tried(old.handshake, h1.clock(), self.done(old))
    }

    /// As `ok`, when the packet to send may have been taken off the queue already.
    pub open spec fn taking(&self, from: From) -> bool {
        &&& self.journal.inv() && self.wf()
        &&& self.s() == (State { waiting: self.s().waiting, ..self.state() }) && rest(self.s(), from) == self.state().waiting
        &&& self.ring_ok(self.s().sessions) && self.turn_ok(self.s().sessions, self.s().made)
        &&& from is Queue ==> self.s().waiting.len() > 0
        &&& self.notes_ok()
    }

    pub proof fn indices_held(&self, m: Map<u32, model::Session>)
        requires self.ring_ok(m), !self.turn@.holds(),
        ensures self.indices_ok(),
    {
        assert forall|i: int| 0 <= i < 8 implies ((#[trigger] self.sessions@[i]) matches Some(x) ==>
            x.receiving_index.wf() && x.receiving_index.table.id() == self.handshake.index_table.id()) by {
            if let Some(x) = self.sessions@[i] { assert(ring::is_one(x, self.timers.session_timers@[i] as nat, self.handshake.index_table.id(), m)); }
        }
    }

    /// A change of the timers that the model does not see.
    pub proof fn ticked_ok(&self, old: Tunn<R>)
        requires old.ok(), only_ticked(old, *self),
        ensures self.ok(),
    {
        assert(self.state() =~= old.state());
    }

    /// One action more: what it sends and takes is counted, by `t` and `r`, and the timers keep no new time but what the clock says.
    pub proof fn noted(&self, old: Tunn<R>, e: Event, t: usize, r: usize)
        requires
            old.notes_ok(), self.journal.inv(), self.journal.events() == old.journal.events().push(e), self.journal.sent@@ == old.journal.sent@@ + outputs(old.s(), e),
            self.s().clock == self.timers.at(TimeCurrent), times_from(old.timers, self.timers, self.timers.at(TimeCurrent)),
            t == adds_out(outputs(old.s(), e)) || wraps(t, adds_out(outputs(old.s(), e))),
            r == adds_in(e, outputs(old.s(), e)) || wraps(r, adds_in(e, outputs(old.s(), e))),
            self.tx_bytes == old.tx_bytes.wrapping_add(t), self.rx_bytes == old.rx_bytes.wrapping_add(r),
        ensures self.notes_ok(),
    {
        hide(inv);
        reveal(led_to);
        counted_more(old.tx_bytes, old.rx_bytes, old.journal.events(), old.journal.sent@@, e, outputs(old.s(), e), t, r);
        shown_more(old.timers, self.timers, old.journal.events(), e, self.s().clock);
    }

    /// Create a new tunnel using own private key and the peer public key.
    // [port, T1] [port, T5] [port, T6] [port, T11] [port, T13]
    #[verifier::spinoff_prover]
    pub fn new_with_rng<H: Host>(
        static_private: x25519::StaticSecret,
        peer_static_public: x25519::PublicKey,
        preshared_key: Option<PresharedKey>,
        persistent_keepalive: Option<u16>,
        index_table: IndexTable<R>,
        jitter_rng: R,
        host: &mut H,
        Tracked(page): Tracked<Page>,
    ) -> (t: Self)
        requires page.id() == index_table.id().book, page.value().len() == 0,
        ensures
            t.ready(*host), t.journal.events().len() == 1, t.handshake.index_table == index_table,
            t.journal.events()[0] matches Event::Open { id, wall, steady, zero } && id == (Identity {
                secret: static_private@, public: public_of(static_private@), peer: peer_static_public@,
                psk: match preshared_key { Some(k) => k@, None => zeros(32) },
            }) && old(host).clock() <= steady <= zero <= host.clock() && wall < horizon(),
            t.journal.state() == advance(initial(), t.journal.events()[0]), host.drawn() == old(host).drawn(),
            t.journal.received@@ == ins(t.journal.events()), t.journal.sent@@.len() == 0,
            host.dates() == old(host).dates().push((t.journal.events()[0]->wall)), host.looks() == old(host).looks() + 2, t.journal.page@ == page,
            t.timers.set_to(persistent_keepalive), t.settings() == (Settings { every: t.timers.persistent_keepalive, params: TimerParams::usual(), shared: preshared_key }),
            t.session_counter == 0, t.current == 0, t.tx_bytes == 0, t.rx_bytes == 0, t.handshake.last_rtt is None,
    {
        hide(Journal::numbered);
        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);
        let handshake = Handshake::new(
            static_private,
            static_public,
            peer_static_public,
            index_table,
            preshared_key,
            host,
        );
        let mut t = Tunn {
            handshake,
            sessions: [None, None, None, None, None, None, None, None],
            current: 0,
            session_counter: 0,
            tx_bytes: 0,
            rx_bytes: 0,

            packet_queue: VecDeque::new(),
            timers: Timers::new(persistent_keepalive, host),

            jitter_rng,
            journal: Journal::new(Tracked(page)),
            turn: Tracked(Turn::begin()),
        };
        let ghost j0 = t.journal;
        let ghost e = Event::Open {
            id: t.handshake.id(), wall: t.handshake.stamper.duration_at_start as nat, steady: t.handshake.stamper.instant_at_start.t as nat,
            zero: t.timers.time_started.t as nat,
        };
        t.journal.act(Ghost(e));
        proof {
            ring::none(t.sessions@, t.timers.session_timers@, t.handshake.index_table.id());
            assert(t.s().sessions == Map::<u32, model::Session>::empty());
            assert(t.handshake.pending() =~= Map::empty());
            assert(octets(t.packet_queue@) =~= Seq::empty());
            assert(t.s() =~= t.state());
            assert(t.journal.events() =~= seq![e]);
            assert(t.journal.received@@ =~= ins(seq![e]));
            reveal_with_fuel(outs, 2);
            assert(outs(j0.state(), seq![e]) =~= seq![]);
            nothing_counted(t.journal.events(), t.journal.sent@@);
            nothing_kept(t.timers, t.journal.events());
        }
        t
    }

    /// Check if the tunnel handshake has expired.
    // [port, T11] [port, T14]
    pub fn is_expired(&self) -> (b: bool)
        requires self.ok(),
        ensures b == self.s().gave_up,
    {
        self.handshake.is_expired()
    }

    /// Drop all sessions and reset the handshake and timing state.
    ///
    /// After this, the tunnel behaves as if freshly created: the next outgoing
    /// packet (or persistent keepalive) initiates a new handshake. Used when
    /// resuming a suspended device to avoid reusing a stale session.
    #[verifier::spinoff_prover]
    // [port, T11] [port, T14] [port, T1]
    pub fn reset<H: Host>(&mut self, host: &mut H)
        requires old(self).ready(*old(host)),
        ensures self.ready(*host), self.ran(*old(self), *old(host), *host), self.done(*old(self)) == seq![Event::Reset { reading: host.clock() }], self.stays(*old(self)),
    {
        let ghost (t0, h0, s0) = (*self, *host, self.s());
        proof { self.indices_held(s0.sessions); }
        self.clear_all(host);
        self.handshake.reset(Tracked(self.turn.borrow_mut()));
        let ghost e = Event::Reset { reading: host.clock() };
        self.journal.act(Ghost(e));
        proof {
            fed_one(e, h0, *host);
            ring::none(self.sessions@, self.timers.session_timers@, self.handshake.index_table.id());
            assert(self.handshake.pending() =~= Map::empty());
            assert(octets(self.packet_queue@) =~= Seq::empty());
            assert(self.s() =~= self.state());
            self.noted(t0, e, 0, 0);
        }
    }

    /// Update the private key and clear existing sessions.
    // [port, T3] [port, T7] [port, T13]
    #[verifier::spinoff_prover]
    pub fn set_static_private<H: Host>(
        &mut self,
        static_private: x25519::StaticSecret,
        static_public: x25519::PublicKey,
        host: &H,
    )
        requires old(self).ready(*host), static_public@ == public_of(static_private@),
        ensures self.ready(*host), self.ran(*old(self), *host, *host), self.done(*old(self)) == seq![Event::SetKey { secret: static_private@, public: static_public@ }],
            self.stays(*old(self)),
    {
        let ghost s0 = self.s();
        proof { self.indices_held(s0.sessions); }
        self.handshake
            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));
        self.drop_sessions();
        let ghost e = Event::SetKey { secret: static_private@, public: static_public@ };
        self.journal.act(Ghost(e));
        proof {
            fed_one(e, *host, *host);
            ring::none(self.sessions@, self.timers.session_timers@, self.handshake.index_table.id());
            assert(self.handshake.pending() =~= Map::empty());
            assert(self.s() =~= self.state());
            self.noted(*old(self), e, 0, 0);
        }
    }

    /// `for s in &mut self.sessions { *s = None; }`
    // [port, T3] [port, T7]
    pub(super) fn drop_sessions(&mut self)
        requires old(self).indices_ok(),
        ensures *self == (Tunn { sessions: self.sessions, ..*old(self) }), vacant(self.sessions@),
    {
        for i in 0..N_SESSIONS
            invariant
                N_SESSIONS == 8, *self == (Tunn { sessions: self.sessions, ..*old(self) }), old(self).indices_ok(),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.sessions@[j]) is None,
                forall|j: int| i <= j < 8 ==> #[trigger] self.sessions@[j] == old(self).sessions@[j],
        {
            assert(self.sessions@[i as int] == old(self).sessions@[i as int]);
            if let Some(s) = self.sessions[i].take() {
                s.free(Tracked(self.turn.borrow_mut()));
            }
        }
    }

    /// Update the preshared key used for future handshakes.
    ///
    /// The new key is only mixed in by subsequent handshakes. The current
    /// session will therefore keep working until it is rekeyed, so changing
    /// the key does not interrupt traffic.
    // Not invalidating current sessions matches the Linux kernel, which updates
    // the key in place and never tears down the session on a configuration change.
    #[verifier::spinoff_prover]
    // [port, T11] [port, T14] [port, T1]
    pub fn set_preshared_key<H: Host>(&mut self, preshared_key: Option<PresharedKey>, host: &H)
        requires old(self).ready(*host),
        ensures
            self.ready(*host), self.went(*old(self), *host, *host), self.settings() == (Settings { shared: preshared_key, ..old(self).settings() }),
            self.done(*old(self)) == seq![Event::SetPsk { psk: match preshared_key { Some(k) => k@, None => zeros(32) } }],
            self.journal.did(old(self).journal, seq![Event::SetPsk { psk: match preshared_key { Some(k) => k@, None => zeros(32) } }]), self.stays(*old(self)),
    {
        self.handshake.set_preshared_key(preshared_key);
        let ghost e = Event::SetPsk { psk: self.handshake.id().psk };
        self.journal.act(Ghost(e));
        proof {
            fed_one(e, *host, *host);
            assert(self.s() =~= self.state());
            self.noted(*old(self), e, 0, 0);
        }
    }

    /// Get the current preshared key.
    // [port, T11] [port, T14]
    pub fn preshared_key(&self) -> (k: Option<&PresharedKey>)
        requires self.ok(),
        ensures self.settings().shared == match k { Some(k) => Some(*k), None => None }, self.s().id.psk == match k { Some(k) => k@, None => zeros(32) },
    {
        self.handshake.preshared_key()
    }

    /// Encapsulate a single packet.
    ///
    /// If there's an active session, return the encapsulated packet. Otherwise, if needed, return
    /// a handshake initiation. `None` is returned if a handshake is already in progress. In that
    /// case, the packet is added to a queue.
    ///
    /// `packet` will be padded with `0`s to a multiple of 16 bytes, clamped to not exceed MTU.
    ///
    /// # Spec compliance
    /// See section 5.4.6 of the [whitepaper](https://www.wireguard.com/papers/wireguard.pdf).
    // [port, T3]
    pub fn handle_outgoing_packet<H: Host>(
        &mut self,
        packet: Packet,
        tun_mtu: u16,
        Ghost(from): Ghost<From>,
        host: &mut H,
    ) -> (r: Option<WgKind>)
        requires
            old(self).taking(from), old(self).s().seen <= old(host).clock(), old(self).handshake.timely(old(host).clock()), packet@.len() <= 0xffff,
            match from {
                From::Caller { packet: p, mtu } => p == packet@ && mtu == tun_mtu,
                From::Queue { mtu } => old(self).s().waiting[0] == packet@ && mtu == tun_mtu,
                _ => false,
            },
        ensures self.ready(*host), self.ran(*old(self), *old(host), *host), sent_or_waits(old(self).s(), from, self.done(*old(self)), r), self.stays(*old(self)),
    {
        let packet = pad_to_x16(packet, tun_mtu);
        self.dangerously_handle_outgoing_packet(packet, Ghost(from), host)
    }

    /// Encapsulate a single packet.
    ///
    /// If there's an active session, return the encapsulated packet. Otherwise, if needed, return
    /// a handshake initiation. `None` is returned if a handshake is already in progress. In that
    /// case, the packet is added to a queue.
    ///
    /// `packet` will not automatically be padded correctly according to section 5.4.6 of the
    /// [whitepaper](https://www.wireguard.com/papers/wireguard.pdf), [`Self::handle_outgoing_packet`] and [`pad_to_x16`].
    // [port, T5]
    #[verifier::spinoff_prover]
    pub(super) fn dangerously_handle_outgoing_packet<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>, host: &mut H) -> (r: Option<WgKind>)
        requires
            old(self).taking(from), old(self).s().seen <= old(host).clock(), old(self).handshake.timely(old(host).clock()), packet@.len() <= 0xffff, plain(old(self).s(), from) == packet@, !(from is Raw),
        ensures self.ready(*host), self.ran(*old(self), *old(host), *host), sent_or_waits(old(self).s(), from, self.done(*old(self)), r), self.stays(*old(self)),
    {
        hide(Journal::numbered);
        let ghost (t0, h0, s0) = (*self, *host, self.s());
        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {
            Ok(encapsulated_packet) => {
                proof { fed_one(Event::Send { from }, h0, *host); }
                Some(WgKind::Data(encapsulated_packet))
            }
            Err(packet) => {
                // If there is no session, queue the packet for future retry
                self.queue_packet(packet, Ghost(from));
                let ghost t1 = *self;
                proof { fed_one(Event::Wait { from }, h0, *host); }
                // Initiate a new handshake if none is in progress
                let r = self.format_handshake_initiation(false, host);
                proof {
                    then(t0, t1, *self, h0, h0, *host);
                    assert(self.done(t0).skip(1) =~= self.done(t1));
                }
                match r { Some(p) => Some(WgKind::HandshakeInit(p)), None => None }
            }
        }
    }

    /// Encapsulate a single packet into a [`WgData`].
    ///
    /// Returns `Err(original_packet)` if there is no active session, or if the active session's
    /// sending counter has reached `REJECT_AFTER_MESSAGES`.
    // [port, T2] [port, T5] [port, T8]
    #[verifier::spinoff_prover]
    pub fn encapsulate_with_session<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)
        requires old(self).taking(from), plain(old(self).s(), from) == packet@,
        ensures
            can_send(old(self).s()) ==> (r matches Ok(d) && self.ok() && self.journal.did(old(self).journal, seq![Event::Send { from }])
                && outputs(old(self).s(), Event::Send { from }) == seq![Msg::Net(Wire::Data(d@))] && self.s().seen == old(self).s().seen
                && self.handshake == old(self).handshake && self.settings() == old(self).settings() && self.stays(*old(self))),
            !can_send(old(self).s()) ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),
    {
        hide(Journal::numbered);
        let ghost (t0, s0) = (*self, self.s());
        let current = self.current;
        let ghost slot = current as int % 8;
        proof { if self.sessions@[slot] is Some { assert(ring::is_one(self.sessions@[slot]->0, self.timers.session_timers@[slot] as nat, self.handshake.index_table.id(), s0.sessions)); } }
        if let Some(ref mut session) = self.sessions[current % N_SESSIONS] {
            // Send the packet using an established session
            let packet = match session.format_packet_data::<H>(packet) {
                Ok(p) => p,
                Err(p) => {
                    assert(self.sessions =~= t0.sessions);
                    return Err(p);
                }
            };
            let ghost t1 = *self;
            self.timer_tick(TimeLastPacketSent);
            // Exclude Keepalive packets from timer update.
            if !packet.is_keepalive() {
                self.timer_tick(TimeLastDataPacketSent);
            }
            let n = packet.byte_len();
            self.tx_bytes = self.tx_bytes.wrapping_add(n);
            let ghost e = Event::Send { from };
            self.journal.act(Ghost(e));
            proof {
                let i = s0.current->0;
                let (x, y) = (self.sessions@[slot]->0, self.s().sessions[i]);
                ring::change(t0.sessions@, t0.timers.session_timers@, t0.handshake.index_table.id(), s0.sessions, slot, x, y);
                assert(self.sessions@ =~= t0.sessions@.update(slot, Some(x)));
                self.same_turn(t0, self.s().sessions);
                assert(self.s() =~= self.state());
                self.noted(t0, e, n, 0);
            }
            Ok(packet)
        } else {
            Err(packet)
        }
    }

    /// Process an incoming WireGuard packet from the network.
    ///
    /// This dispatches to the appropriate handler based on packet type.
    // [port, T3]
    #[verifier::spinoff_prover]
    pub fn handle_incoming_packet<H: Host>(&mut self, packet: WgKind, host: &mut H) -> (r: TunnResult)
        requires old(self).ready(*old(host)),
        ensures
            self.ready(*host), self.ran(*old(self), *old(host), *host), took(old(self).s(), packet@, self.done(*old(self)), r),
            // what is refused changes nothing: no session, no timer, no counter of the statistics
            r is Err ==> *self == (Tunn { journal: self.journal, ..*old(self) }),
            self.moves_on(*old(self), self.done(*old(self))[0], host.clock()),
    {
        let ghost (w, h0) = (packet@, *host);
        let r = match packet {
            WgKind::HandshakeInit(p) => self.handle_handshake_init(p, host),
            WgKind::HandshakeResp(p) => self.handle_handshake_response(p, host),
            WgKind::CookieReply(p) => self.handle_cookie_reply(&p, host),
            WgKind::Data(p) => self.handle_data(p, host),
        };
        match r {
            Ok(r) => r,
            Err(e) => {
                self.journal.act(Ghost(Event::Refuse { m: w }));
                proof {
                    fed_one(Event::Refuse { m: w }, h0, *host);
                    assert(self.state() =~= old(self).state());
                    self.noted(*old(self), Event::Refuse { m: w }, 0, 0);
                }
                TunnResult::Err(e)
            }
        }
    }

    /// What a handler does with a message that the model lets in, and with one it does not.
    pub open spec fn handled<H: Host>(&self, old: Tunn<R>, h0: H, h1: H, w: Wire, r: Result<TunnResult, WireGuardError>) -> bool {
        match objection(old.s(), w) {
            None => r matches Ok(x) && self.ready(h1) && self.ran(old, h0, h1) && took(old.s(), w, self.done(old), x) && self.moves_on(old, self.done(old)[0], h1.clock()),
            Some(y) => r matches Err(e) && why(e) == Some(y) && *self == old && only_looked(h0, h1, 1),
        }
    }

    // [port, T2] [port, T5] [port, T11]
    #[verifier::spinoff_prover]
    fn handle_handshake_init<H: Host>(
        &mut self,
        p: WgHandshakeInit,
        host: &mut H,
    ) -> (r: Result<TunnResult, WireGuardError>)
        requires old(self).ready(*old(host)),
        ensures self.handled(*old(self), *old(host), *host, Wire::Initiation(p@), r),
    {
        hide(Journal::numbered);
        hide(Journal::owes);
        hide(Journal::kept);
        hide(fed);
        hide(can);
        hide(judge_initiation);
        hide(response);
        hide(responder_keys);
        hide(inv);
        hide(run);
        hide(legal);
        hide(outs);
        hide(ring::held);
        let ghost (t0, h0, s0) = (*self, *host, self.s());
        let n_bytes = WgHandshakeInit::LEN;
        let ghost m = p@;
        let (packet, mut session) = self.handshake.receive_handshake_initialization(p, host, Tracked(self.turn.borrow_mut()), Tracked(self.journal.page.borrow_mut()))?;
        self.rx_bytes = self.rx_bytes.wrapping_add(n_bytes);
        proof { self.indices_held(s0.sessions); }
        ring::fresh(&mut session.receiving_index, &self.sessions);

        // Store new session in next slot
        let slot = self.next_session_slot();
        let ghost x = session;
        self.put_session(slot, session);

        self.timer_tick(TimeLastPacketReceived);
        self.timer_tick(TimeLastPacketSent);
        self.timer_tick_session_established(false, slot); // New session established, we are not the initiator

        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeResp::LEN);

        let ghost gone = index_in(t0.sessions@, slot as int);
        let ghost lost = match t0.handshake.previous.sent() { Some((i, _)) => Some(i), None => None };
        let ghost e = Event::Respond { m, index: packet.sender_idx, secret: host.drawn().last(), lost, gone };
        proof {
            t0.room(slot as int);
            t0.absent(packet.sender_idx);
            may_respond(s0, m, packet.sender_idx, host.drawn().last(), lost, gone);
            one_drawn(t0.journal, self.journal, e, packet.sender_idx);
        }
        self.journal.act_with(Ghost(e));
        proof {
            fed_one(e, h0, *host);
            assert(self.s().sessions[packet.sender_idx].since == t0.timers.at(TimeCurrent));
            self.created(t0, x, self.s().sessions[packet.sender_idx], slot as int, gone);
            assert(self.handshake.pending() =~= without(s0.pending, lost));
            assert(self.s().latest == self.state().latest && self.s().asked == self.state().asked && self.s().trying == self.state().trying);
            assert(self.s().established == self.state().established && self.s().current == self.state().current && self.s().waiting == self.state().waiting);
            assert(self.s() =~= self.state());
            self.noted(t0, e, 92, 148);
        }

        Ok(TunnResult::WriteToNetwork(WgKind::HandshakeResp(packet)))
    }

    // [port, T2] [port, T5] [port, T9]
    #[verifier::spinoff_prover]
    fn handle_handshake_response<H: Host>(
        &mut self,
        p: WgHandshakeResp,
        host: &mut H,
    ) -> (r: Result<TunnResult, WireGuardError>)
        requires old(self).ready(*old(host)),
        ensures self.handled(*old(self), *old(host), *host, Wire::Response(p@), r),
    {
        hide(ring::held);
        hide(Handshake::timely);
        hide(round_trip);
        hide(Journal::numbered);
        let ghost (t0, h0, s0) = (*self, *host, self.s());
        let mut session = self.handshake.receive_handshake_response(&p, host)?;
        self.rx_bytes = self.rx_bytes.wrapping_add(WgHandshakeResp::LEN);

        let keepalive_packet = match session.format_packet_data::<H>(Packet::new()) {
            Ok(p) => p,
            Err(_) => vstd::pervasive::unreached(),
        };
        // Store new session in next slot
        proof { self.indices_held(s0.sessions); }
        let slot = self.next_session_slot();
        let ghost x = session;
        self.put_session(slot, session);

        self.timer_tick(TimeLastPacketReceived);
        self.timer_tick_session_established(true, slot); // New session established, we are the initiator
        self.set_current_session(slot);

        let n = keepalive_packet.byte_len();
        self.tx_bytes = self.tx_bytes.wrapping_add(n);

        let ghost gone = index_in(t0.sessions@, slot as int);
        let ghost e = Event::Complete { m: p@, gone };
        proof {
            t0.room(slot as int);
            may_complete(s0, p@, gone);
            no_session(s0, p@.receiver);
        }
        self.journal.act(Ghost(e));
        proof {
            fed_one(e, h0, *host);
            self.created(t0, x, self.s().sessions[p@.receiver], slot as int, gone);
            assert(self.handshake.pending() =~= s0.pending.remove(p@.receiver));
            assert(self.s() =~= self.state());
            self.noted(t0, e, n, 92);
        }

        Ok(TunnResult::WriteToNetwork(WgKind::Data(keepalive_packet))) // Send a keepalive as a response
    }

    #[verifier::spinoff_prover]
    // [port, T11] [port, T14] [port, T1]
    fn handle_cookie_reply<H: Host>(&mut self, p: &WgCookieReply, host: &H) -> (r: Result<TunnResult, WireGuardError>)
        requires old(self).ready(*host),
        ensures self.handled(*old(self), *host, *host, Wire::CookieReply(p@), r),
    {
        let ghost (t0, s0) = (*self, self.s());
        self.handshake.receive_cookie_reply::<H>(p)?;
        self.timer_tick(TimeCookieReceived);
        let ghost e = Event::Cookie { m: p@ };
        self.journal.act(Ghost(e));
        proof {
            fed_one(e, *host, *host);
            assert(self.s() =~= self.state());
            self.noted(t0, e, 0, 0);
        }

        Ok(TunnResult::Done)
    }

    /// Update the slot index of the currently used session, if needed.
    // [port, T11] [port, T14]
    fn set_current_session(&mut self, new_slot: usize)
        requires new_slot < 8,
        ensures
            *self == (Tunn { current: self.current, ..*old(self) }), old(self).current < 8 ==> self.current < 8,
            ({
                let (c, t) = (old(self).current as int % 8, old(self).timers.session_timers@);
                self.current as int % 8 == if old(self).sessions@[c] is None || t[new_slot as int] >= t[c] { new_slot as int } else { c }
            }),
    {
        let cur_slot = self.current;
        if cur_slot == new_slot {
            // There is nothing to do, already using this session, this is the common case
            return;
        }
        if self.sessions[cur_slot % N_SESSIONS].is_none()
            || self.timers.session_timers[new_slot % N_SESSIONS]
                >= self.timers.session_timers[cur_slot % N_SESSIONS]
        {
            self.current = new_slot;
        }
    }

    /// Get the next round-robin session slot index.
    // [fix F1] Skip the current slot so a new responder session cannot send before confirmation.
    fn next_session_slot(&mut self) -> (slot: usize)
        ensures
            *self == (Tunn { session_counter: self.session_counter, ..*old(self) }), slot < 8, slot != old(self).current as int % 8,
            slot == ring::slot_after(old(self).session_counter as int % 8, old(self).current as int % 8), self.session_counter as int % 8 == (slot + 1) % 8,
            self.session_counter == ring::searched(old(self).session_counter, old(self).current),
    {
        let mut slot = self.session_counter % N_SESSIONS;
        self.session_counter = self.session_counter.wrapping_add(1);
        if slot == self.current % N_SESSIONS {
            slot = self.session_counter % N_SESSIONS;
            self.session_counter = self.session_counter.wrapping_add(1);
        }
        slot
    }

    /// Place a session into the given slot.
    ///
    /// If the slot was occupied, the old session is dropped, and its index given back to the shared table.
    // [port, T7]
    fn put_session(&mut self, slot: usize, session: Session<R>)
        requires old(self).indices_ok(), slot < 8,
        ensures *self == (Tunn { sessions: self.sessions, ..*old(self) }), self.sessions@ == old(self).sessions@.update(slot as int, Some(session)),
    {
        assert(slot % N_SESSIONS == slot);
        if let Some(old) = replace(&mut self.sessions[slot % N_SESSIONS], Some(session)) {
            old.free(Tracked(self.turn.borrow_mut()));
        }
        assert(self.sessions@ =~= old(self).sessions@.update(slot as int, Some(session)));
    }

    /// Decrypt a data packet, and return a [`TunnResult::WriteToTunnel`] (`Ipv4` or `Ipv6`) if
    /// successful.
    #[verifier::spinoff_prover]
    // [port, T11] [port, T14] [port, T1]
    fn handle_data<H: Host>(&mut self, packet: WgData, host: &H) -> (r: Result<TunnResult, WireGuardError>)
        requires old(self).ready(*host),
        ensures self.handled(*old(self), *host, *host, Wire::Data(packet@), r),
    {
        hide(Journal::numbered);
        let ghost e = Event::Deliver { m: packet@ };
        let decapsulated_packet = self.decapsulate_with_session::<H>(packet)?;

        let ghost t1 = *self;
        if !decapsulated_packet.is_empty() {
            self.timer_tick(TimeLastDataPacketReceived);
        }
        proof {
            self.ticked_ok(t1);
            fed_one(e, *host, *host);
        }

        Ok(TunnResult::WriteToTunnel(decapsulated_packet))
    }

    /// Decrypt a WireGuard data packet using the current session.
    ///
    /// # Errors
    ///
    /// Returns an error if decryption fails or no valid session exists.
    // [port, T3] [port, T5] [port, T8] [port, T9]
    #[verifier::spinoff_prover]
    pub fn decapsulate_with_session<H: Host>(
        &mut self,
        packet: WgData,
    ) -> (r: Result<Packet, WireGuardError>)
        requires old(self).ok(),
        ensures match judge_data(old(self).s(), packet@) {
            Ok(p) => r matches Ok(q) && q@ == p && self.ok() && self.settings() == old(self).settings() && self.journal.did(old(self).journal, seq![Event::Deliver { m: packet@ }]) && self.s().seen == old(self).s().seen
                && self.handshake == old(self).handshake && self.stays(*old(self)),
            Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),
        },
    {
        hide(Journal::numbered);
        let ghost (t0, s0, m) = (*self, self.s(), packet@);
        let r_idx = packet.header.receiver_idx;

        // Search for the matching session. Almost always self.current, but older
        // sessions may still receive packets during a key transition.
        let mut found: Option<usize> = None;
        for i in 0..N_SESSIONS
            invariant
                N_SESSIONS == 8, *self == t0,
                found is None ==> forall|j: int| 0 <= j < i ==> !ring::named(#[trigger] self.sessions@[j], r_idx),
                found matches Some(j) ==> j < 8 && ring::named(self.sessions@[j as int], r_idx),
        {
            if found.is_none() {
                if let Some(s) = &self.sessions[i] {
                    if s.receiving_index.value() == r_idx { found = Some(i); }
                }
            }
        }
        let slot = match found {
            Some(slot) => slot,
            None => {
                assert(!ring::present(self.sessions@, r_idx));
                return Err(WireGuardError::NoCurrentSession);
            }
        };
        let ghost x = s0.sessions[r_idx];
        assert(ring::is_one(self.sessions@[slot as int]->0, self.timers.session_timers@[slot as int] as nat, self.handshake.index_table.id(), s0.sessions));

        let decapsulated_packet = match &mut self.sessions[slot] {
            Some(session) => match session.receive_packet_data::<H>(packet, Ghost(x)) {
                Ok(p) => p,
                Err(e) => {
                    assert(self.sessions =~= t0.sessions);
                    return Err(e);
                }
            },
            None => vstd::pervasive::unreached(),
        };

        self.set_current_session(slot);

        self.timer_tick(TimeLastPacketReceived);
        self.rx_bytes = self.rx_bytes.wrapping_add(decapsulated_packet.len());
        let ghost e = Event::Deliver { m };
        self.journal.act(Ghost(e));
        proof {
            let y = self.sessions@[slot as int]->0;
            ring::change(t0.sessions@, t0.timers.session_timers@, t0.handshake.index_table.id(), s0.sessions, slot as int, y, taken(x, m.counter as nat));
            assert(self.sessions@ =~= t0.sessions@.update(slot as int, Some(y)));
            self.same_turn(t0, self.s().sessions);
            let c = t0.current as int % 8;
            if t0.sessions@[c] is Some { assert(ring::is_one(t0.sessions@[c]->0, t0.timers.session_timers@[c] as nat, t0.handshake.index_table.id(), s0.sessions)); }
            assert(self.s() =~= self.state());
            self.noted(t0, e, 0, decapsulated_packet@.len() as usize);
        }

        Ok(decapsulated_packet)
    }

    /// Return a new handshake if appropriate, or `None` otherwise.
    ///
    /// If `force_resend` is true will send a new handshake, even if a handshake
    /// is already in progress (for example when a handshake times out).
    // [port, T2] [port, T11]
    #[verifier::spinoff_prover]
    pub fn format_handshake_initiation<H: Host>(
        &mut self,
        force_resend: bool,
        host: &mut H,
    ) -> (r: Option<WgHandshakeInit>)
        requires old(self).ready(*old(host)),
        ensures
            self.ready(*host), self.ran(*old(self), *old(host), *host),
            ({
                let p = match r { Some(p) => Some(WgKind::HandshakeInit(p)), None => None };
                if force_resend { initiates(old(self).s(), self.done(*old(self)), p) } else { asks(old(self).s(), self.done(*old(self)), p) }
            }),
            r is None ==> *self == *old(self), self.stays(*old(self)),
    {
        hide(run);
        hide(Journal::kept);
        hide(Journal::owes);
        hide(initiates);
        hide(Journal::numbered);
        hide(legal);
        hide(outs);
        hide(fed);
        let ghost (t0, h0, s0) = (*self, *host, self.s());
        if self.handshake.is_in_progress() && !force_resend {
            proof { did_nothing(self.journal); fed_nothing(h0, *host); }
            return None;
        }

        if self.handshake.is_expired() {
            self.timers.clear(host);
            let ghost e = Event::Restart { reading: host.clock() };
            proof { t0.may_restart(host.clock()); }
            self.journal.act(Ghost(e));
            proof {
                fed_one(e, h0, *host);
                assert(self.s() =~= self.state());
                self.noted(t0, e, 0, 0);
            }
        } else {
            proof { did_nothing(self.journal); fed_nothing(h0, *host); }
        }
        let ghost (t1, h1, s1) = (*self, *host, self.s());

        let starting_new_handshake = !self.handshake.is_in_progress();

        let (packet, Ghost(reading)) = self.handshake.format_handshake_initiation(host, Tracked(self.turn.borrow_mut()), Tracked(self.journal.page.borrow_mut()));
        proof { self.indices_held(s1.sessions); }
        if let HandshakeState::InitSent(s) = &mut self.handshake.state {
            ring::fresh(&mut s.local_index, &self.sessions);
        }

        if starting_new_handshake {
            self.timer_tick(TimeLastHandshakeStarted);
        }
        self.timer_tick(TimeLastPacketSent);
        self.update_rekey_timeout();

        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeInit::LEN);

        let ghost lost = match t1.handshake.previous.sent() { Some((i, _)) => Some(i), None => None };
        let ghost e = Event::Initiate { index: packet.sender_idx, secret: host.drawn().last(), reading, lost };
        proof {
            t1.absent(packet.sender_idx);
            assert(can(s1, e));
            one_drawn(t1.journal, self.journal, e, packet.sender_idx);
        }
        self.journal.act_with(Ghost(e));
        proof {
            assert(self.handshake.pending() =~= advance(s1, e).pending);
            assert(self.s() =~= self.state());
            fed_one(e, h1, *host);
            self.noted(t1, e, 148, 0);
            initiated_after(t0, t1, *self, h0, h1, *host, e, packet);
        }

        Some(packet)
    }

    /// Sample a new deadline for the handshake initiation retry timer.
    // [port, T3]
    fn update_rekey_timeout(&mut self)
        ensures only_ticked(*old(self), *self), self.timers.same_settings(old(self).timers),
    {
        proof { reveal(times_of); }
        self.timers.rekey_timeout = self.sample_timer(self.timers.params.rekey_timeout);
    }

    /// Encapsulate and return all queued packets: one step of upstream's iterator. The caller goes on until it gets `None`.
    // [port, T3]
    #[verifier::spinoff_prover]
    pub fn next_queued_packet<H: Host>(
        &mut self,
        tun_mtu: u16,
        host: &mut H,
    ) -> (r: Option<WgKind>)
        requires old(self).ready(*old(host)),
        ensures
            self.ready(*host), self.ran(*old(self), *old(host), *host),
            if old(self).s().waiting.len() == 0 { self.done(*old(self)).len() == 0 && r is None } else {
                sent_or_waits(old(self).s(), From::Queue { mtu: tun_mtu as nat }, self.done(*old(self)), r)
            },
            old(self).s().waiting.len() == 0 ==> *self == (Tunn { packet_queue: self.packet_queue, ..*old(self) }), self.stays(*old(self)),
    {
        hide(Journal::numbered);
        let ghost t0 = *self;
        match self.dequeue_packet() {
            Some(packet) => {
                proof {
                    octets_first(t0.packet_queue@);
                    assert(self.s() =~= State { waiting: self.s().waiting, ..self.state() });
                    assert(packet@.len() <= 0xffff) by { assert(t0.packet_queue@[0]@.len() <= 0xffff); }
                }
                self.handle_outgoing_packet(packet, tun_mtu, Ghost(From::Queue { mtu: tun_mtu as nat }), host)
            }
            None => {
                proof { did_nothing(self.journal); fed_nothing(*host, *host); }
                None
            }
        }
    }

    /// Push packet to the back of the queue.
    #[verifier::spinoff_prover]
    // [port, T11] [port, T14]
    fn queue_packet(&mut self, packet: Packet, Ghost(from): Ghost<From>)
        requires old(self).taking(from), packet@.len() <= 0xffff, plain(old(self).s(), from) == packet@, !(from is Raw), !can_send(old(self).s()),
        ensures self.ok(), self.journal.did(old(self).journal, seq![Event::Wait { from }]), self.s().seen == old(self).s().seen, self.handshake == old(self).handshake,
            self.settings() == old(self).settings(), self.stays(*old(self)),
    {
        hide(Journal::numbered);
        hide(run);
        hide(legal);
        hide(outs);
        let ghost q = self.packet_queue@;
        if self.packet_queue.len() < MAX_QUEUE_DEPTH {
            // Drop if too many are already in queue
            self.packet_queue.push_back(packet);
        }
        let ghost e = Event::Wait { from };
        self.journal.act(Ghost(e));
        proof {
            octets_push(q, packet);
            assert(octets(q).len() == q.len());
            assert(self.s().waiting == self.state().waiting);
            assert(self.s() =~= self.state());
            self.noted(*old(self), e, 0, 0);
        }
    }

    // [port, T11]
    fn dequeue_packet(&mut self) -> (p: Option<Packet>)
        ensures
            *self == (Tunn { packet_queue: self.packet_queue, ..*old(self) }),
            match p {
                Some(p) => old(self).packet_queue@.len() > 0 && p == old(self).packet_queue@[0] && self.packet_queue@ == old(self).packet_queue@.skip(1),
                None => old(self).packet_queue@.len() == 0 && self.packet_queue@ == old(self).packet_queue@,
            },
    {
        let p = self.packet_queue.pop_front();
        assert(p is Some ==> self.packet_queue@ =~= old(self).packet_queue@.skip(1));
        p
    }

    /// Return stats from the tunnel:
    /// * Time since last handshake
    /// * Data bytes sent
    /// * Data bytes received
    // [port, T12]
    pub fn stats<H: Host>(&self, host: &mut H) -> (r: (Option<Duration>, usize, usize, Option<u32>))
        requires self.ready(*old(host)),
        ensures
            self.ready(*host), only_looked(*old(host), *host, 1), r.0 is Some == (self.s().current is Some),
            r.0 matches Some(d) ==> d == elapsed(host.clock(), self.s().zero, self.s().clock) - self.s().established,
            r.1 == self.tx_bytes && r.2 == self.rx_bytes && r.3 == self.handshake.last_rtt,
    {
        let time = self.time_since_last_handshake(host);
        let tx_bytes = self.tx_bytes;
        let rx_bytes = self.rx_bytes;
        let rtt = self.handshake.last_rtt;

        (time, tx_bytes, rx_bytes, rtt)
    }
}

/// Try to pad `packet` with `0`s such that `packet.len().is_multiple_of(16)`.
///
/// The padding is clamped to not exceed `tun_mtu`.
///
/// # Spec compliance
/// The WireGuard whitepaper says that the "UDP packet" size must not exceed MTU after padding.
/// A literal interpretation would imply keeping track of the route MTU for each peer.
/// Using the MTU from the TUN device instead is a simpler, more reasonable, approach.
/// `wireguard-go` uses this same method.
// [port, T2] [port, T3] [port, T10]
pub(super) fn pad_to_x16(mut packet: Packet, tun_mtu: u16) -> (r: Packet)
    requires packet@.len() <= 0xffff,
    ensures r@ == pad(packet@, tun_mtu as nat), r@.len() <= 0xffff,
{
    let ghost p = packet@;
    if packet.len().is_multiple_of(16) {
        assert(pad(p, tun_mtu as nat) =~= p);
        return packet;
    }

    let padded_packet_len = {
        let mtu = tun_mtu as usize;

        // Checking the mtu is inherently racey, so we need to be tolerant if packet.len() > mtu.
        next_multiple_of_16(packet.len()).min(mtu).max(packet.len())
    };

    packet.buf.resize(padded_packet_len, 0);
    assert(packet@ =~= pad(p, tun_mtu as nat));

    packet
}

// ---- the coupling, action by action ----

/// The index of an attempt names no session.
proof fn no_session(s: State, i: u32)
    requires inv(s), s.pending.contains_key(i),
    ensures !s.sessions.contains_key(i),
{
}

proof fn in_use_is_confirmed(s: State)
    requires inv(s),
    ensures s.current matches Some(i) ==> s.sessions.contains_key(i) && s.sessions[i].confirmed,
{
}

/// What the guard of `Respond` asks for.
proof fn may_respond(s: State, m: Initiation, index: u32, secret: Bytes, lost: Option<u32>, gone: Option<u32>)
    requires
        s.open, objection(s, Wire::Initiation(m)) is None, lost matches Some(i) ==> s.pending.contains_key(i) && s.trying != Some(i),
        !s.sessions.contains_key(index), !without(s.pending, lost).contains_key(index), may_go(s, gone),
    ensures can(s, Event::Respond { m, index, secret, lost, gone }),
{
}

/// What the guard of `Complete` asks for.
proof fn may_complete(s: State, m: Response, gone: Option<u32>)
    requires s.open, objection(s, Wire::Response(m)) is None, may_go(s, gone),
    ensures can(s, Event::Complete { m, gone }),
{
}

impl<R: Rng> Tunn<R> {
    /// The fields stand to `t` as `state_match` says, whatever the log says.
    pub open spec fn sees(&self, t: State) -> bool {
        self.wf() && self.ring_ok(t.sessions) && self.turn_ok(t.sessions, t.made) && (State { seen: t.seen, sessions: t.sessions, made: t.made, past: t.past, ..self.state() }) == t
    }

    /// After the clock was set and the old sessions dropped.
    pub proof fn after_ageing(&self, before: Tunn<R>, reading: nat, now: Duration)
        requires
            before.ok(), now == elapsed(reading, before.s().zero, before.s().clock),
            *self == (Tunn { sessions: self.sessions, timers: self.timers, journal: self.journal, ..before }), self.timers.wf(),
            self.journal.page == before.journal.page,
            self.timers == (Timers { timers: self.timers.timers, session_timers: self.timers.session_timers, ..before.timers }),
            self.timers.timers@ == before.timers.timers@.update(0, now),
            forall|i: int| 0 <= i < 8 ==> ring::aged(before.sessions@[i], before.timers.session_timers@[i], #[trigger] self.sessions@[i], self.timers.session_timers@[i], now),
        ensures self.sees(at_clock(before.s(), reading)), self.indices_ok(),
    {
        hide(inv);
        let s0 = before.s();
        let s = State { seen: reading, ..s0 };
        let table = self.handshake.index_table.id();
        ring::dropped(before.sessions@, before.timers.session_timers@, self.sessions@, self.timers.session_timers@, table, s, now);
        let c = self.current as int % 8;
        assert(ring::aged(before.sessions@[c], before.timers.session_timers@[c], self.sessions@[c], self.timers.session_timers@[c], now));
        if let Some(x) = before.sessions@[c] { assert(ring::is_one(x, before.timers.session_timers@[c] as nat, table, s0.sessions)); }
        self.indices_held(at_clock(s0, reading).sessions);
        let t = at_clock(s0, reading);
        assert forall|i: int| 0 <= i < 8 implies ring::left(before.sessions@[i], s0.sessions, #[trigger] self.sessions@[i], t.sessions) by {
            assert(ring::aged(before.sessions@[i], before.timers.session_timers@[i], self.sessions@[i], self.timers.session_timers@[i], now));
            if let Some(x) = self.sessions@[i] { assert(ring::is_one(x, self.timers.session_timers@[i] as nat, table, t.sessions)); }
        }
        ring::turn_kept(before.sessions@, s0.sessions, self.sessions@, t.sessions, before.session_counter as int % 8, s0.made);
        assert((State { seen: t.seen, sessions: t.sessions, made: t.made, past: t.past, ..self.state() }) =~= t);
    }

    /// What it is to be ready.
    pub proof fn starts<H: Host>(&self, h: H)
        requires self.ready(h),
        ensures
            self.ok(), self.journal.inv(), self.wf(), self.notes_ok(), self.indices_ok(), self.s().open, self.s().seen <= h.clock(), self.handshake.timely(h.clock()),
            self.s().clock == self.timers.at(TimeCurrent), self.s().zero == self.timers.time_started.t,
    {
        self.indices_held(self.s().sessions);
    }

    pub proof fn may_take<H: Host>(&self, h: H)
        requires self.ready(h),
        ensures self.taking(From::Timer), self.s().seen <= h.clock(), self.handshake.timely(h.clock()),
    {
    }

    /// The clock was set, and that is all so far.
    pub proof fn clocked<H: Host>(&self, before: Tunn<R>, h0: H, h1: H, e: Event)
        requires
            self.sees(self.s()), self.notes_ok(), self.handshake.timely(h1.clock()), self.handshake.state == before.handshake.state,
            self.handshake.previous == before.handshake.previous, self.journal.did(before.journal, seq![e]), e is Clock, reading_of(e) == Some(self.s().seen), before.s().seen <= h0.clock(),
            h0.clock() <= self.s().seen <= h1.clock(), only_looked(h0, h1, 2), self.handshake.index_table.id() == before.handshake.index_table.id(),
            self.settings() == before.settings(),
        ensures self.ready(h1), self.ran(before, h0, h1), self.done(before) == seq![e],
    {
        hide(inv);
        fed_one(e, h0, h1);
        assert(self.s() =~= self.state());
    }

    /// The timers gave up and were started again.
    pub proof fn restarted<H: Host>(&self, mid: Tunn<R>, u: State, h1: H, h2: H)
        requires
            mid.sees(u), mid.s() == (State { gave_up: true, ..cleared(u) }), only_looked(h1, h2, 1), u.seen <= h1.clock(),
            self.journal.did(mid.journal, seq![Event::Restart { reading: h2.clock() }]),
            *self == (Tunn { sessions: self.sessions, packet_queue: self.packet_queue, handshake: self.handshake, timers: self.timers, journal: self.journal, ..mid }),
            vacant(self.sessions@), self.packet_queue@.len() == 0, self.timers.wf(), self.timers.time_started == mid.timers.time_started,
            self.handshake.wf(), self.handshake.state is Expired, self.handshake.previous is Expired, self.handshake.same_party(mid.handshake),
            self.handshake.cookies == mid.handshake.cookies, self.handshake.last_handshake_timestamp == mid.handshake.last_handshake_timestamp,
            mid.notes_ok(), self.journal.sent@@ == mid.journal.sent@@ + outputs(mid.s(), Event::Restart { reading: h2.clock() }),
            times_from(mid.timers, self.timers, self.timers.at(TimeCurrent)), self.handshake.last_rtt == mid.handshake.last_rtt, mid.handshake.timely(h1.clock()),
            forall|n: TimerName| #[trigger] self.timers.at(n) == elapsed(h2.clock(), mid.timers.time_started.t as nat, mid.timers.at(TimeCurrent)),
        ensures
            self.ready(h2), fed(seq![Event::Restart { reading: h2.clock() }], h1, h2),
            self.handshake.tried(mid.handshake, h2.clock(), seq![Event::Restart { reading: h2.clock() }]),
    {
        hide(inv);
        let e = Event::Restart { reading: h2.clock() };
        assert(self.s() == advance(mid.s(), e)) by { reveal_with_fuel(run, 2); assert(seq![e].drop_last() =~= seq![]); }
        ring::none(self.sessions@, self.timers.session_timers@, self.handshake.index_table.id());
        assert(self.handshake.pending() =~= Map::empty());
        assert(octets(self.packet_queue@) =~= Seq::empty());
        assert(self.s() =~= self.state());
        assert(self.journal.events() =~= mid.journal.events().push(e));
        self.noted(mid, e, 0, 0);
        fed_one(e, h1, h2);
    }

    /// The session in the slot that the search finds may make room.
    #[verifier::spinoff_prover]
    pub proof fn room(&self, slot: int)
        requires self.ok(), slot == ring::slot_after(self.session_counter as int % 8, self.current as int % 8),
        ensures may_go(self.s(), index_in(self.sessions@, slot)),
    {
        hide(in_turn);
        self.in_use();
        ring::turn_room(self.sessions@, self.timers.session_timers@, self.handshake.index_table.id(), self.s().sessions, self.session_counter as int % 8, self.s().made,
            self.current as int % 8);
        if let Some(x) = self.sessions@[slot] {
            assert(ring::is_one(x, self.timers.session_timers@[slot] as nat, self.handshake.index_table.id(), self.s().sessions));
            assert(!ring::named(self.sessions@[self.current as int % 8], x.receiving_index.value));
        }
    }

    /// The session in use is confirmed.
    #[verifier::spinoff_prover]
    proof fn in_use(&self)
        requires self.ok(),
        ensures self.sessions@[self.current as int % 8] matches Some(z) ==> self.s().sessions[z.receiving_index.value].confirmed,
    {
        hide(in_turn);
        hide(held);
        hide(inv);
        hide(Journal::numbered);
        in_use_is_confirmed(self.s());
    }

    /// What was sent or received under a session leaves the others their turn.
    #[verifier::spinoff_prover]
    proof fn same_turn(&self, before: Tunn<R>, n: Map<u32, model::Session>)
        requires
            before.ring_ok(before.s().sessions), before.turn_ok(before.s().sessions, before.s().made), self.session_counter == before.session_counter,
            forall|i: int| 0 <= i < 8 ==> ring::left(before.sessions@[i], before.s().sessions, #[trigger] self.sessions@[i], n),
        ensures self.turn_ok(n, before.s().made),
    {
        ring::turn_kept(before.sessions@, before.s().sessions, self.sessions@, n, self.session_counter as int % 8, before.s().made);
    }

    /// After giving up, the way on is to start again.
    pub proof fn may_restart(&self, reading: nat)
        requires self.ok(), self.s().gave_up, reading >= self.s().seen,
        ensures can(self.s(), Event::Restart { reading }),
    {
    }

    /// An index of no slot is an index of no session.
    pub proof fn absent(&self, k: u32)
        requires self.ok(),
        ensures !ring::present(self.sessions@, k) ==> !self.s().sessions.contains_key(k),
    {
    }

    /// The session `x` of the model's `y` was put into `slot`, which is not the one in use, and the timers were set.
    pub proof fn created(&self, before: Tunn<R>, x: Session<R>, y: model::Session, slot: int, gone: Option<u32>)
        requires
            before.ok(), x.is(y), y.since == before.timers.at(TimeCurrent), y.nth == before.s().made, gone == index_in(before.sessions@, slot),
            slot == ring::slot_after(before.session_counter as int % 8, before.current as int % 8), self.session_counter as int % 8 == (slot + 1) % 8,
            self.session_counter == ring::searched(before.session_counter, before.current),
            self.handshake.index_table == before.handshake.index_table, x.receiving_index.table.id() == before.handshake.index_table.id(),
            !before.s().sessions.contains_key(x.receiving_index.value), self.sessions@ == before.sessions@.update(slot, Some(x)),
            self.timers.session_timers@ == before.timers.session_timers@.update(slot, before.timers.timers@[0]),
        ensures
            self.ring_ok(without(before.s().sessions, gone).insert(x.receiving_index.value, y)),
            self.turn_ok(without(before.s().sessions, gone).insert(x.receiving_index.value, y), before.s().made + 1),
    {
        hide(in_turn);
        before.in_use();
        ring::searched_once(before.session_counter, before.current, before.s().made);
        ring::turn_put(before.sessions@, before.timers.session_timers@, before.handshake.index_table.id(), before.s().sessions, before.session_counter as int % 8,
            before.s().made, before.current as int % 8, slot, x, y);
        ring::put(before.sessions@, before.timers.session_timers@, before.handshake.index_table.id(), before.s().sessions, slot, x, y, before.timers.timers@[0]);
    }
}

} // verus!
