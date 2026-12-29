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
//! A device, run: tunnels that share one index table, and any calls on them in any order, with any messages from the network.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::safety::inv;
use crate::protocol::WireGuard::state::{self as model, *};
use super::errors::WireGuardError;
use super::handshake::HandshakeState;
use super::host::{horizon, Host, Rng};
use super::index_table::{blank, book_right, was_taken, Index, IndexTable, Page, Receipt, Tokens};
use super::lock::Turn;
use vstd::resource::map::GhostSubmap;
use vstd::rwlock::RwLockPredicate;
use super::journal::*;
use super::packet::*;
use super::psk::PresharedKey;
use super::ring;
use super::session::Session;
use super::timers::*;
use super::tunn::*;
use super::x25519::{PublicKey, StaticSecret};

verus! {

/// What one tunnel is made of.
pub struct Setup<R> { pub secret: StaticSecret, pub peer: PublicKey, pub psk: Option<PresharedKey>, pub keepalive: Option<u16>, pub jitter: R }

/// One call on a tunnel.
pub enum Op {
    /// This message arrives.
    Incoming(WgKind),
    /// The caller sends a packet.
    Outgoing { packet: Packet, mtu: u16 },
    /// The caller sends a packet as it is, or not at all.
    Raw(Packet),
    /// The first of the waiting packets is tried again.
    Queued { mtu: u16 },
    /// The timers run.
    Timers,
    /// The caller asks for a handshake.
    Initiate { force: bool },
    Reset,
    SetKey(StaticSecret),
    SetPsk(Option<PresharedKey>),
    SetKeepalive(Option<u16>),
    SetParams(TimerParams),
}

/// What the call gives.
pub enum Got {
    Handled(TunnResult),
    Sent(Option<WgKind>),
    /// The packet was not sent, and is the caller's again.
    Unsent(Packet),
    Ran(Result<Option<WgKind>, WireGuardError>),
    Nothing,
}

/// The generator of the table at the end, and for each tunnel the places at which it gave the indices of that tunnel's actions.
pub struct Draws<R> { pub dice: R, pub places: Seq<Seq<nat>> }

/// What a run leaves for the claim: how each tunnel was opened, the host and all tunnels before each call and at the end, and what each call did.
pub struct Trace<H, R: Rng> {
    pub opened: Seq<Event>,
    pub hosts: Seq<H>,
    pub states: Seq<Seq<State>>,
    pub did: Seq<Seq<Event>>,
    pub tunnels: Seq<Seq<Tunn<R>>>,
}

/// The packet is an IP packet, so that its length is at most 65535.
pub open spec fn ip_sized(op: Op) -> bool { op matches Op::Outgoing { packet, mtu } ==> packet@.len() <= 0xffff }

/// What a call on a tunnel in state `s` does, and what it gives.
pub open spec fn answers(s: State, op: Op, es: Seq<Event>, got: Got) -> bool {
    match op {
        Op::Incoming(m) => got matches Got::Handled(r) && took(s, m@, es, r),
        Op::Outgoing { packet, mtu } => got matches Got::Sent(r) && sent_or_waits(s, From::Caller { packet: packet@, mtu: mtu as nat }, es, r),
        Op::Raw(packet) => if can_send(s) {
            es == seq![Event::Send { from: From::Raw { packet: packet@ } }] && (got matches Got::Sent(r) && sends(s, es[0], r))
        } else { es.len() == 0 && got == Got::Unsent(packet) },
        Op::Queued { mtu } => got matches Got::Sent(r) && if s.waiting.len() == 0 { es.len() == 0 && r is None } else { sent_or_waits(s, From::Queue { mtu: mtu as nat }, es, r) },
        Op::Timers => got matches Got::Ran(r) && timers_ran(s, es, r),
        Op::Initiate { force } => got matches Got::Sent(r) && if force { initiates(s, es, r) } else { asks(s, es, r) },
        Op::Reset => got is Nothing && es.len() == 1 && es[0] is Reset,
        Op::SetKey(k) => got is Nothing && es == seq![Event::SetKey { secret: k@, public: public_of(k@) }],
        Op::SetPsk(k) => got is Nothing && es == seq![Event::SetPsk { psk: match k { Some(k) => k@, None => zeros(32) } }],
        Op::SetKeepalive(_) => got is Nothing && es.len() == 0,
        Op::SetParams(_) => got is Nothing && es.len() == 0,
    }
}

/// What the caller has chosen for a tunnel after this call, if it was `s` before.
pub open spec fn tuned(s: Settings, op: Op) -> Settings {
    match op {
        Op::SetKeepalive(seconds) => Settings { every: interval(seconds), ..s },
        Op::SetParams(params) => Settings { params, ..s },
        Op::SetPsk(shared) => Settings { shared, ..s },
        _ => s,
    }
}

/// What the caller has chosen for tunnel `j`, by these calls: for each setting what it said last.
pub open spec fn chosen<R>(x: Setup<R>, ops: Seq<(usize, Op)>, j: int) -> Settings
    decreases ops.len(),
{
    if ops.len() == 0 { Settings { every: interval(x.keepalive), params: TimerParams::usual(), shared: x.psk } } else {
        let s = chosen(x, ops.drop_last(), j);
        if ops.last().0 == j { tuned(s, ops.last().1) } else { s }
    }
}

/// How a tunnel is opened, the clock read between `h0` and `h1`.
pub open spec fn opens<R: Rng, H: Host>(x: Setup<R>, e: Event, h0: H, h1: H) -> bool {
    e matches Event::Open { id, wall, steady, zero } && {
        &&& id == (Identity { secret: x.secret@, public: public_of(x.secret@), peer: x.peer@, psk: match x.psk { Some(k) => k@, None => zeros(32) } })
        &&& h0.clock() <= steady <= zero <= h1.clock() && wall < horizon()
    }
}

/// The number at place `n` was not passed over: it is the index of an action, or an action had it before.
pub open spec fn accounted(given: Seq<u32>, places: Seq<Seq<nat>>, n: int) -> bool {
    exists|j: int, i: int| 0 <= j < places.len() && 0 <= i < places[j].len() && #[trigger] places[j][i] <= n && given[places[j][i] as int] == given[n]
}

/// Each allocation has its own draw position. Positions increase within one tunnel.
/// A skipped draw repeats a value at an earlier allocated position. Values may recur.
/// No correspondence with individual call intervals or global call order is required.
pub open spec fn draws_right<R: Rng>(d: Draws<R>, before: Seq<u32>, all: Seq<Seq<Event>>) -> bool {
    let given = d.dice.rolled();
    &&& before.len() <= given.len() && given.take(before.len() as int) == before && d.places.len() == all.len()
    &&& forall|j: int| 0 <= j < all.len() ==> (#[trigger] d.places[j]).len() == indexes(all[j]).len()
    &&& forall|j: int, i: int| 0 <= j < all.len() && 0 <= i < d.places[j].len() ==>
        before.len() <= #[trigger] d.places[j][i] < given.len() && given[d.places[j][i] as int] == indexes(all[j])[i]
    &&& forall|j: int, i: int, k: int, l: int| 0 <= j < all.len() && 0 <= i < d.places[j].len() && 0 <= k < all.len() && 0 <= l < d.places[k].len() && (j != k || i != l)
        ==> #[trigger] d.places[j][i] != #[trigger] d.places[k][l]
    &&& forall|j: int, i: int, l: int| 0 <= j < all.len() && 0 <= i < l < d.places[j].len() ==> #[trigger] d.places[j][i] < #[trigger] d.places[j][l]
    &&& forall|n: int| before.len() <= n < given.len() ==> #[trigger] accounted(given, d.places, n)
}

/// The index names something of this tunnel's.
pub open spec fn uses(s: State, k: u32) -> bool { s.sessions.contains_key(k) || s.pending.contains_key(k) }

pub open spec fn apart(a: State, b: State) -> bool { forall|k: u32| !(#[trigger] uses(a, k) && uses(b, k)) }

/// No index names something in two tunnels.
pub open spec fn all_apart(v: Seq<State>) -> bool { forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && i != j ==> apart(#[trigger] v[i], #[trigger] v[j]) }

/// The actions of tunnel `j`, call by call.
pub open spec fn theirs(ops: Seq<(usize, Op)>, did: Seq<Seq<Event>>, j: int) -> Seq<Event>
    decreases did.len(),
{
    if did.len() == 0 { seq![] } else {
        let before = theirs(ops, did.drop_last(), j);
        if ops[did.len() - 1].0 == j { before + did.last() } else { before }
    }
}

/// Call `k` was made on its tunnel, did what the contract says on what the host gave then, and left the others alone.
pub open spec fn call_right<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, k: int) -> bool {
    let (j, op) = ops[k];
    let s = t.states[k][j as int];
    &&& answers(s, op, t.did[k], gots[k]) && legal(s, t.did[k])
    &&& fed(t.did[k], t.hosts[k], t.hosts[k + 1])
    &&& t.states[k + 1] == t.states[k].update(j as int, run(s, t.did[k]))
}

/// Every call was made, in order, and gave what it should; and at no time did two tunnels have an index in common.
pub open spec fn run_right<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>) -> bool {
    &&& gots.len() == ops.len() && t.did.len() == ops.len() && t.hosts.len() == ops.len() + 1 && t.states.len() == ops.len() + 1
    &&& forall|k: int| 0 <= k < ops.len() ==> #[trigger] call_right(ops, gots, t, k)
    &&& forall|k: int| 0 <= k <= ops.len() ==> all_apart(#[trigger] t.states[k])
}

/// A boundary contains the actual tunnels, including the fields absent from the model.
pub open spec fn snapshot<R: Rng, H: Host>(v: Seq<Tunn<R>>, states: Seq<State>, h: H) -> bool {
    &&& v.len() == states.len()
    &&& forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j]).ready(h) && v[j].s() == states[j]
}

/// The same two adjacent rows must explain the call, its answer and the next call's starting point.
pub open spec fn concrete_step<R: Rng, H: Host>(v: Seq<Tunn<R>>, w: Seq<Tunn<R>>, request: (usize, Op), got: Got,
    es: Seq<Event>, h0: H, h1: H) -> bool {
    let (j, op) = (request.0 as int, request.1);
    let (a, b) = (v[j], w[j]);
    &&& j < v.len() && w == v.update(j, b)
    &&& b.went(a, h0, h1) && b.done(a) == es && b.settings() == tuned(a.settings(), op)
    &&& got matches Got::Handled(TunnResult::Err(_)) ==> b == (Tunn { journal: b.journal, ..a })
    &&& if op is Incoming { b.moves_on(a, es[0], h1.clock()) } else { b.stays(a) }
}

/// The constructed prefix has one more boundary than replies and ends at the returned vector.
pub open spec fn concrete_run<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, v: Seq<Tunn<R>>) -> bool {
    &&& t.tunnels.len() == gots.len() + 1 && t.tunnels.last() == v
    &&& forall|k: int| 0 <= k <= gots.len() ==> #[trigger] snapshot(t.tunnels[k], t.states[k], t.hosts[k])
    &&& forall|k: int| 0 <= k < gots.len() ==>
        #[trigger] concrete_step(t.tunnels[k], t.tunnels[k + 1], ops[k], gots[k], t.did[k], t.hosts[k], t.hosts[k + 1])
}

/// The journal records the inputs and outputs of its actions in order. Some calls have no action.
pub open spec fn logged(j: Journal, opened: Event, es: Seq<Event>) -> bool {
    &&& j.inv() && j.events() == seq![opened] + es && legal(advance(initial(), opened), es) && can(initial(), opened)
    &&& j.state() == run(advance(initial(), opened), es)
    &&& j.input@@ == ins(seq![opened] + es) && j.output@@ == outs(advance(initial(), opened), es)
}

// ---- no index twice ----

/// An index in hand names nothing of `b`.
fn clear_of<R: Rng>(x: &mut Index<R>, b: &Tunn<R>)
    requires old(x).wf(), b.ok(), b.handshake.index_table.id() == old(x).table.id(),
    ensures x.wf(), *x == *old(x), !uses(b.s(), x.value),
{
    proof { b.indices_held(b.s().sessions); }
    ring::fresh(x, &b.sessions);
    b.handshake.differs(x);
    proof {
        b.absent(x.value);
        assert(b.s().pending == b.handshake.pending());
    }
}

/// The tunnels `a` and `b` have no index in common.
#[verifier::spinoff_prover]
fn part<R: Rng>(a: &mut Tunn<R>, b: &Tunn<R>)
    requires old(a).ok(), b.ok(), old(a).handshake.index_table.id() == b.handshake.index_table.id(),
    ensures
        *a == *old(a),
        apart(a.s(), b.s()),
{
    let ghost (a0, s) = (*a, a.s());
    let ghost (t, table) = (a.timers.session_timers@, a.handshake.index_table.id());
    for i in 0..N_SESSIONS
        invariant
            N_SESSIONS == 8, b.ok(), a0.ok(), a0.handshake.index_table.id() == b.handshake.index_table.id(),
            *a == a0, table == a0.handshake.index_table.id(), t == a0.timers.session_timers@, s == a0.s(),
            ring::held(a.sessions@, t, table, s.sessions), ring::in_turn(a.sessions@, s.sessions, a0.session_counter as int % 8, s.made),
            ring::index_in(a.sessions@, a0.current as int % 8) == s.current,
            forall|j: int| 0 <= j < i ==> ((#[trigger] a.sessions@[j]) matches Some(x) ==> !uses(b.s(), x.receiving_index.value)),
    {
        let ghost v = a.sessions@;
        if let Some(x) = &mut a.sessions[i] {
            proof { assert(ring::is_one(v[i as int]->0, t[i as int] as nat, table, s.sessions)); }
            clear_of(&mut x.receiving_index, b);
        }
        proof {
            assert(a.sessions =~= a0.sessions);
            ring::same_ring(v, a.sessions@, t, table, s.sessions, a0.current as int % 8);
            ring::turn_kept(v, s.sessions, a.sessions@, s.sessions, a0.session_counter as int % 8, s.made);
        }
    }
    if let HandshakeState::InitSent(x) = &mut a.handshake.state { clear_of(&mut x.local_index, b); }
    if let HandshakeState::InitSent(x) = &mut a.handshake.previous { clear_of(&mut x.local_index, b); }
    proof {
        assert(a.handshake.pending() =~= a0.handshake.pending());
        assert(a.s() =~= a.state());
        assert forall|k: u32| !(#[trigger] uses(a.s(), k) && uses(b.s(), k)) by {
            if s.sessions.contains_key(k) { assert(ring::present(a.sessions@, k)); }
        }
    }
}

/// `x` has no index in common with any of the others.
#[verifier::spinoff_prover]
fn part_all<R: Rng>(x: &mut Tunn<R>, v: &Vec<Tunn<R>>, Ghost(table): Ghost<Tokens>)
    requires old(x).ok(), old(x).handshake.index_table.id() == table, forall|m: int| 0 <= m < v@.len() ==> (#[trigger] v@[m]).ok() && v@[m].handshake.index_table.id() == table,
    ensures
        *x == *old(x),
        forall|m: int| 0 <= m < v@.len() ==> apart(x.s(), (#[trigger] v@[m]).s()),
{
    hide(Tunn::ok);
    hide(Tunn::settings);
    for m in 0..v.len()
        invariant
            *x == *old(x), x.ok(), x.handshake.index_table.id() == table,
            forall|k: int| 0 <= k < v@.len() ==> (#[trigger] v@[k]).ok() && v@[k].handshake.index_table.id() == table,
            forall|k: int| 0 <= k < m ==> apart(x.s(), (#[trigger] v@[k]).s()),
    {
        part(x, &v[m]);
    }
}

// ---- the run ----

/// One call.
#[verifier::spinoff_prover]
pub fn call<R: Rng, H: Host>(t: &mut Tunn<R>, op: Op, host: &mut H) -> (got: Got)
    requires old(t).ready(*old(host)), ip_sized(op),
    ensures
        t.ready(*host), t.went(*old(t), *old(host), *host), answers(old(t).s(), op, t.done(*old(t)), got),
        t.settings() == tuned(old(t).settings(), op),
        got matches Got::Handled(TunnResult::Err(_)) ==> *t == (Tunn { journal: t.journal, ..*old(t) }),
        if op is Incoming { t.moves_on(*old(t), t.done(*old(t))[0], host.clock()) } else { t.stays(*old(t)) },
{
    hide(took);
    hide(sent_or_waits);
    hide(timers_ran);
    hide(initiates);
    hide(can_send);
    hide(Tunn::ok);
    hide(inv);
    hide(run);
    hide(legal);
    hide(outs);
    hide(fed);
    let ghost (t0, h0) = (*t, *host);
    match op {
        Op::Incoming(m) => Got::Handled(t.handle_incoming_packet(m, host)),
        Op::Outgoing { packet, mtu } => {
            let ghost from = From::Caller { packet: packet@, mtu: mtu as nat };
            proof { reveal(Tunn::ok); }
            Got::Sent(t.handle_outgoing_packet(packet, mtu, Ghost(from), host))
        },
        Op::Raw(packet) => {
            let ghost from = From::Raw { packet: packet@ };
            proof { reveal(Tunn::ok); }
            match t.encapsulate_with_session::<H>(packet, Ghost(from)) {
                Ok(p) => {
                    proof { fed_one(Event::Send { from }, h0, *host); }
                    Got::Sent(Some(WgKind::Data(p)))
                },
                Err(p) => {
                    proof { did_nothing(t.journal); fed_nothing(h0, *host); }
                    Got::Unsent(p)
                },
            }
        },
        Op::Queued { mtu } => Got::Sent(t.next_queued_packet(mtu, host)),
        Op::Timers => Got::Ran(t.update_timers(host)),
        Op::Initiate { force } => {
            let r = t.format_handshake_initiation(force, host);
            Got::Sent(match r { Some(p) => Some(WgKind::HandshakeInit(p)), None => None })
        },
        Op::Reset => { t.reset(host); Got::Nothing },
        Op::SetKey(k) => {
            let public = PublicKey::from_secret::<H>(&k);
            t.set_static_private(k, public, host);
            Got::Nothing
        },
        Op::SetPsk(k) => { t.set_preshared_key(k, host); Got::Nothing },
        Op::SetKeepalive(s) => {
            proof { reveal(Tunn::ok); }
            t.set_persistent_keepalive(s);
            proof { did_nothing(t.journal); fed_nothing(h0, *host); }
            Got::Nothing
        },
        Op::SetParams(p) => {
            proof { reveal(Tunn::ok); }
            t.dangerously_set_timer_params(p);
            proof { did_nothing(t.journal); fed_nothing(h0, *host); }
            Got::Nothing
        },
    }
}

/// Every tunnel is ready, and its log holds what `t` says that it did; page `j` of the table's book is the page of tunnel `j`.
pub open spec fn standing<R: Rng, H: Host>(v: Seq<Tunn<R>>, table: IndexTable<R>, h: H, ops: Seq<(usize, Op)>, t: Trace<H, R>) -> bool {
    &&& t.opened.len() == v.len() && t.states.len() > 0 && t.states.last().len() == v.len() && all_apart(t.states.last())
    &&& forall|j: int| 0 <= j < v.len() ==> stands_one(#[trigger] v[j], table, h, t.opened[j], theirs(ops, t.did, j), t.states.last()[j])
        && v[j].journal.page@.key() == j
}

pub open spec fn stands_one<R: Rng, H: Host>(x: Tunn<R>, table: IndexTable<R>, h: H, opened: Event, es: Seq<Event>, s: State) -> bool {
    x.ready(h) && x.handshake.index_table.id() == table.id() && x.s() == s && logged(x.journal, opened, es)
}

/// `d` more, and the log holds that too.
proof fn logged_more(j0: Journal, j1: Journal, opened: Event, es: Seq<Event>, d: Seq<Event>)
    requires logged(j0, opened, es), j1.did(j0, d),
    ensures logged(j1, opened, es + d),
{
    hide(advance);
    hide(can);
    hide(outputs);
    hide(inputs);
    hide(inv);
    hide(run);
    hide(legal);
    hide(outs);
    let s = advance(initial(), opened);
    run_more(s, es, d);
    assert(seq![opened] + es + d =~= seq![opened] + (es + d));
    assert(ins(seq![opened] + es) + ins(d) =~= ins(seq![opened] + (es + d)));
    assert(j1.input@@ =~= ins(seq![opened] + (es + d)));
}

proof fn logged_first(j: Journal, opened: Event)
    requires j.inv(), j.events() == seq![opened], can(initial(), opened), j.state() == advance(initial(), opened), j.received@@ == ins(seq![opened]), j.sent@@.len() == 0,
    ensures logged(j, opened, seq![]),
{
    hide(inv);
    assert(seq![opened] + Seq::<Event>::empty() =~= seq![opened]);
    assert(j.output@@ =~= Seq::<Msg>::empty());
}

/// A new tunnel stands with the others: it has no index yet.
proof fn opened_one<R: Rng, H: Host>(v: Seq<Tunn<R>>, table: IndexTable<R>, h0: H, h1: H, ops: Seq<(usize, Op)>, t: Trace<H, R>, x: Tunn<R>, opened: Event, u: Trace<H, R>)
    requires
        standing(v, table, h0, ops, t), t.did.len() == 0, t.states.len() == 1, h0.clock() <= h1.clock(),
        stands_one(x, table, h1, opened, seq![], advance(initial(), opened)), opened is Open, x.journal.page@.key() == v.len(),
        u == (Trace { opened: t.opened.push(opened), states: seq![t.states[0].push(advance(initial(), opened))], hosts: u.hosts, ..t }),
    ensures standing(v.push(x), table, h1, ops, u),
{
    hide(Tunn::ok);
    let w = v.push(x);
    assert forall|j: int| 0 <= j < w.len() implies stands_one(#[trigger] w[j], table, h1, u.opened[j], theirs(ops, u.did, j), u.states.last()[j]) && w[j].journal.page@.key() == j by {
        if j < v.len() { assert(stands_one(v[j], table, h0, t.opened[j], theirs(ops, t.did, j), t.states.last()[j])); }
    }
    let (a, b) = (t.states[0], u.states.last());
    assert forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b.len() && i != j implies apart(#[trigger] b[i], #[trigger] b[j]) by {
        if i < a.len() && j < a.len() { assert(apart(a[i], a[j])); }
    }
}

/// After a call on tunnel `j`, all stand again.
#[verifier::spinoff_prover]
proof fn called_one<R: Rng, H: Host>(v: Seq<Tunn<R>>, table: IndexTable<R>, h0: H, h1: H, ops: Seq<(usize, Op)>, t: Trace<H, R>, x: Tunn<R>, j: int, es: Seq<Event>, u: Trace<H, R>)
    requires
        standing(v, table, h0, ops, t), t.states.len() == t.did.len() + 1, t.did.len() < ops.len(), ops[t.did.len() as int].0 == j, 0 <= j < v.len(),
        x.ready(h1), x.journal.did(v[j].journal, es), h0.clock() <= h1.clock(), x.handshake.index_table.id() == table.id(),
        forall|i: int| 0 <= i < v.len() && i != j ==> apart(x.s(), #[trigger] t.states.last()[i]),
        u == (Trace { opened: t.opened, hosts: t.hosts.push(h1), states: t.states.push(t.states.last().update(j, x.s())), did: t.did.push(es),
            tunnels: t.tunnels.push(v.update(j, x)) }),
    ensures standing(v.update(j, x), table, h1, ops, u),
{
    hide(Tunn::ok);
    hide(run);
    hide(logged);
    let w = v.update(j, x);
    let (a, b) = (t.states.last(), u.states.last());
    assert(u.did.drop_last() =~= t.did);
    assert forall|i: int| 0 <= i < w.len() implies stands_one(#[trigger] w[i], table, h1, u.opened[i], theirs(ops, u.did, i), b[i]) && w[i].journal.page@.key() == i by {
        assert(stands_one(v[i], table, h0, t.opened[i], theirs(ops, t.did, i), a[i]));
        if i == j { logged_more(v[i].journal, x.journal, t.opened[i], theirs(ops, t.did, i), es); }
    }
    assert forall|i: int, k: int| 0 <= i < b.len() && 0 <= k < b.len() && i != k implies apart(#[trigger] b[i], #[trigger] b[k]) by {
        if i == j { assert(apart(x.s(), a[k])); } else if k == j { assert(apart(x.s(), a[i])); } else { assert(apart(a[i], a[k])); }
    }
}

/// The calls made so far are right, and one more is.
proof fn right_more<R: Rng, H: Host>(ops: Seq<(usize, Op)>, g0: Seq<Got>, t: Trace<H, R>, got: Got, u: Trace<H, R>, n: int)
    requires
        0 <= n < ops.len(), g0.len() == n, t.did.len() == n, t.hosts.len() == n + 1, t.states.len() == n + 1,
        forall|k: int| 0 <= k < n ==> #[trigger] call_right(ops, g0, t, k),
        forall|k: int| 0 <= k <= n ==> all_apart(#[trigger] t.states[k]),
        u.did == t.did.push(u.did.last()), u.did.len() == n + 1, u.hosts == t.hosts.push(u.hosts.last()), u.states == t.states.push(u.states.last()),
        call_right(ops, g0.push(got), u, n), all_apart(u.states.last()),
    ensures
        forall|k: int| 0 <= k <= n ==> #[trigger] call_right(ops, g0.push(got), u, k),
        forall|k: int| 0 <= k <= n + 1 ==> all_apart(#[trigger] u.states[k]),
{
    hide(answers);
    hide(legal);
    hide(run);
    hide(fed);
    assert forall|k: int| 0 <= k <= n implies #[trigger] call_right(ops, g0.push(got), u, k) by {
        if k < n {
            assert(call_right(ops, g0, t, k));
            assert(u.states[k] == t.states[k] && u.states[k + 1] == t.states[k + 1] && u.hosts[k] == t.hosts[k] && u.hosts[k + 1] == t.hosts[k + 1] && u.did[k] == t.did[k]);
        }
    }
    assert forall|k: int| 0 <= k <= n + 1 implies all_apart(#[trigger] u.states[k]) by { if k <= n { assert(u.states[k] == t.states[k]); } }
}

/// Extract the concrete/model correspondence from the same invariant used for the log proof.
proof fn last_snapshot<R: Rng, H: Host>(v: Seq<Tunn<R>>, table: IndexTable<R>, h: H, ops: Seq<(usize, Op)>, t: Trace<H, R>)
    requires standing(v, table, h, ops, t),
    ensures snapshot(v, t.states.last(), h),
{
    hide(Tunn::ready);
    hide(logged);
    assert forall|j: int| 0 <= j < v.len() implies (#[trigger] v[j]).ready(h) && v[j].s() == t.states.last()[j] by {
        assert(stands_one(v[j], table, h, t.opened[j], theirs(ops, t.did, j), t.states.last()[j]));
    }
}

proof fn concrete_more<R: Rng, H: Host>(ops: Seq<(usize, Op)>, g: Seq<Got>, got: Got, t: Trace<H, R>, u: Trace<H, R>,
    v: Seq<Tunn<R>>, w: Seq<Tunn<R>>, n: int)
    requires
        g.len() == n, t.did.len() == n, t.hosts.len() == n + 1, t.states.len() == n + 1, concrete_run(ops, g, t, v),
        u.tunnels == t.tunnels.push(w), u.did == t.did.push(u.did.last()), u.states == t.states.push(u.states.last()), u.hosts == t.hosts.push(u.hosts.last()),
        snapshot(w, u.states.last(), u.hosts.last()), concrete_step(v, w, ops[n], got, u.did.last(), t.hosts.last(), u.hosts.last()),
    ensures concrete_run(ops, g.push(got), u, w), u.tunnels[0] == t.tunnels[0],
{
    hide(snapshot);
    hide(concrete_step);
    assert forall|k: int| 0 <= k <= n + 1 implies #[trigger] snapshot(u.tunnels[k], u.states[k], u.hosts[k]) by {
        if k <= n { assert(snapshot(t.tunnels[k], t.states[k], t.hosts[k])); }
    }
    assert forall|k: int| 0 <= k <= n implies
        #[trigger] concrete_step(u.tunnels[k], u.tunnels[k + 1], ops[k], g.push(got)[k], u.did[k], u.hosts[k], u.hosts[k + 1]) by {
        if k < n { assert(concrete_step(t.tunnels[k], t.tunnels[k + 1], ops[k], g[k], t.did[k], t.hosts[k], t.hosts[k + 1])); }
    }
}

/// The first `n` tunnels were opened as asked.
pub open spec fn opened_right<R: Rng, H: Host>(setups: Seq<Setup<R>>, n: int, t: Trace<H, R>, h0: H, h1: H) -> bool {
    // Two steady reads per setup in aggregate, plus one wall read per setup in order.
    &&& h1.looks() == h0.looks() + 2 * n
    &&& h1.dates().len() == h0.dates().len() + n && h1.dates().take(h0.dates().len() as int) == h0.dates()
    &&& forall|j: int| 0 <= j < n ==> opens(#[trigger] setups[j], t.opened[j], h0, h1) && t.states[0][j] == advance(initial(), t.opened[j])
        && t.opened[j]->wall == h1.dates()[h0.dates().len() + j]
}

/// One tunnel more was opened as asked.
proof fn opened_more<R: Rng, H: Host>(setups: Seq<Setup<R>>, i: int, t: Trace<H, R>, h: H, h0: H, h1: H, opened: Event, u: Trace<H, R>)
    requires
        0 <= i < setups.len(), opened_right(setups, i, t, h, h0), opens(setups[i], opened, h0, h1), h.clock() <= h0.clock(), h1.looks() == h0.looks() + 2,
        h1.dates() == h0.dates().push(opened->wall), t.opened.len() == i, t.states.len() == 1, t.states[0].len() == i,
        u == (Trace { opened: t.opened.push(opened), states: seq![t.states[0].push(advance(initial(), opened))], ..t }),
    ensures opened_right(setups, i + 1, u, h, h1),
{
    hide(advance);
    let n = h.dates().len();
    assert(h1.dates().take(n as int) =~= h0.dates().take(n as int));
    assert forall|j: int| 0 <= j < i + 1 implies opens(#[trigger] setups[j], u.opened[j], h, h1) && u.states[0][j] == advance(initial(), u.opened[j])
        && u.opened[j]->wall == h1.dates()[n + j] by {
        if j < i {
            assert(opens(setups[j], t.opened[j], h, h0));
            assert(t.states[0][j] == advance(initial(), t.opened[j]));
        }
    }
}

/// The pages from `i` on are still empty, and nobody's.
pub open spec fn free_pages(m: Map<int, Seq<(nat, u32)>>, i: int, n: int) -> bool {
    forall|p: int| (#[trigger] m.contains_key(p) <==> i <= p < n) && (m.contains_key(p) ==> m[p].len() == 0)
}

/// `opened_right` speaks only of how the tunnels were opened and of their first states.
proof fn opened_same<R: Rng, H: Host>(setups: Seq<Setup<R>>, n: int, t: Trace<H, R>, h0: H, h1: H, u: Trace<H, R>)
    requires opened_right(setups, n, t, h0, h1), u.opened == t.opened, u.states[0] == t.states[0],
    ensures opened_right(setups, n, u, h0, h1),
{
}

/// One tunnel more: the next that the caller asked for, with a page of its own.
#[verifier::spinoff_prover]
fn open_one<R: Rng, H: Host>(
    host: &mut H, table: &IndexTable<R>, x: Setup<R>, Tracked(page): Tracked<Page>, Ghost(setups): Ghost<Seq<Setup<R>>>, Ghost(h): Ghost<H>,
    Ghost(ops): Ghost<Seq<(usize, Op)>>, Ghost(v): Ghost<Seq<Tunn<R>>>, Ghost(t): Ghost<Trace<H, R>>,
) -> (r: (Tunn<R>, Ghost<Trace<H, R>>))
    requires
        v.len() < setups.len(), setups[v.len() as int] == x, standing(v, *table, *old(host), ops, t), t.did.len() == 0, t.states.len() == 1,
        opened_right(setups, v.len() as int, t, h, *old(host)), h.clock() <= old(host).clock(),
        page.id() == table.id().book, page.key() == v.len(), page.value().len() == 0,
    ensures
        standing(v.push(r.0), *table, *host, ops, r.1@), opened_right(setups, v.len() as int + 1, r.1@, h, *host), r.1@.did == t.did, r.1@.states.len() == 1,
        r.1@.hosts == t.hosts, old(host).clock() <= host.clock(), host.drawn() == old(host).drawn(), r.0.settings() == chosen(x, seq![], v.len() as int),
        r.0.handshake.last_rtt is None,
{
    hide(Tunn::ok);
    hide(advance);
    let ghost h0 = *host;
    let tunn = Tunn::new_with_rng(x.secret, x.peer, x.psk, x.keepalive, table.clone(), x.jitter, host, Tracked(page));
    let ghost opened = tunn.journal.events()[0];
    let ghost u = Trace { opened: t.opened.push(opened), states: seq![t.states[0].push(advance(initial(), opened))], ..t };
    proof {
        assert(tunn.journal.events() =~= seq![opened]);
        assert(can(initial(), opened) && tunn.journal.inv()) by { reveal(Tunn::ok); }
        logged_first(tunn.journal, opened);
        assert(theirs(ops, t.did, v.len() as int) == Seq::<Event>::empty());
        opened_one(v, *table, h0, *host, ops, t, tunn, opened, u);
        opened_more(setups, v.len() as int, t, h, h0, *host, opened, u);
    }
    (tunn, Ghost(u))
}

/// The tunnels of a device, opened one after the other.
#[verifier::spinoff_prover]
fn open_all<R: Rng, H: Host>(
    host: &mut H, table: &IndexTable<R>, setups: Vec<Setup<R>>, Ghost(ops): Ghost<Seq<(usize, Op)>>, Tracked(pages): Tracked<GhostSubmap<int, Seq<(nat, u32)>>>,
) -> (r: (Vec<Tunn<R>>, Ghost<Trace<H, R>>))
    requires pages.id() == table.id().book, free_pages(pages@, 0, setups@.len() as int),
    ensures
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).settings() == chosen(setups@[j], seq![], j),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).handshake.last_rtt is None,
        r.0@.len() == setups@.len(), standing(r.0@, *table, *host, ops, r.1@), r.1@.did.len() == 0, r.1@.states.len() == 1,
        r.1@.hosts == seq![*host], r.1@.tunnels == seq![r.0@], old(host).clock() <= host.clock(), host.drawn() == old(host).drawn(),
        opened_right(setups@, setups@.len() as int, r.1@, *old(host), *host), r.1@.opened.len() == setups@.len(), all_apart(r.1@.states[0]),
{
    hide(standing);
    hide(opened_right);
    hide(chosen);
    hide(Tunn::settings);
    let ghost all = setups@;
    let tracked mut pages = pages;
    let mut setups = setups;
    let mut v: Vec<Tunn<R>> = Vec::new();
    let ghost mut t = Trace { opened: seq![], hosts: seq![*host], states: seq![Seq::<State>::empty()], did: Seq::<Seq<Event>>::empty(), tunnels: seq![] };
    let n = setups.len();
    proof {
        assert(host.dates().take(host.dates().len() as int) =~= host.dates());
        assert(opened_right(all, 0, t, *host, *host)) by { reveal(opened_right); }
        assert(standing(v@, *table, *host, ops, t)) by { reveal(standing); }
        assert(setups@ =~= all.skip(0));
    }
    for i in 0..n
        invariant
            n == all.len(), v@.len() == i, setups@ == all.skip(i as int), standing(v@, *table, *host, ops, t), t.did.len() == 0, t.states.len() == 1,
            old(host).clock() <= host.clock(), host.drawn() == old(host).drawn(),
            opened_right(all, i as int, t, *old(host), *host), pages.id() == table.id().book, free_pages(pages@, i as int, n as int),
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).settings() == chosen(all[j], seq![], j),
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).handshake.last_rtt is None,
    {
        let ghost v0 = v@;
        let x = setups.remove(0);
        assert(x == all[i as int]);
        assert(setups@ =~= all.skip(i + 1));
        proof { assert(pages@.contains_key(i as int)); }
        let tracked page = pages.split_points_to(i as int);
        let (tunn, Ghost(u)) = open_one(host, table, x, Tracked(page), Ghost(all), Ghost(*old(host)), Ghost(ops), Ghost(v0), Ghost(t));
        v.push(tunn);
        proof { t = u; }
    }
    proof {
        let u = Trace { hosts: seq![*host], tunnels: seq![v@], ..t };
        assert(standing(v@, *table, *host, ops, u)) by { reveal(standing); }
        opened_same(all, n as int, t, *old(host), *host, u);
        assert(u.opened.len() == n && all_apart(u.states[0])) by { reveal(standing); }
        t = u;
    }
    (v, Ghost(t))
}

/// One turn of the run: tunnel `j` makes its call, and still shares no index with the others.
#[verifier::spinoff_prover]
fn turn<R: Rng, H: Host>(
    v: &mut Vec<Tunn<R>>, table: &IndexTable<R>, j: usize, op: Op, host: &mut H, Ghost(ops): Ghost<Seq<(usize, Op)>>, Ghost(g0): Ghost<Seq<Got>>, Ghost(t0): Ghost<Trace<H, R>>,
) -> (r: (Got, Ghost<Trace<H, R>>))
    requires
        standing(old(v)@, *table, *old(host), ops, t0), t0.did.len() < ops.len(), ops[t0.did.len() as int] == (j, op), j < old(v)@.len(), ip_sized(op),
        t0.hosts.len() == t0.did.len() + 1, t0.states.len() == t0.did.len() + 1, g0.len() == t0.did.len(), t0.hosts.last() == *old(host),
    ensures
        v@.len() == old(v)@.len(), standing(v@, *table, *host, ops, r.1@), call_right(ops, g0.push(r.0), r.1@, t0.did.len() as int),
        r.1@ == (Trace { opened: t0.opened, hosts: t0.hosts.push(*host), states: t0.states.push(r.1@.states.last()), did: t0.did.push(r.1@.did.last()), tunnels: t0.tunnels.push(v@) }),
        concrete_step(old(v)@, v@, (j, op), r.0, r.1@.did.last(), *old(host), *host),
        v@ == old(v)@.update(j as int, v@[j as int]), v@[j as int].settings() == tuned(old(v)@[j as int].settings(), op), all_apart(r.1@.states.last()),
{
    hide(Tunn::ok);
    hide(run);
    hide(legal);
    hide(outs);
    hide(answers);
    hide(logged);
    hide(fed);
    hide(tuned);
    hide(Tunn::settings);
    let ghost (h0, v0, i) = (*host, v@, t0.did.len() as int);
    let ghost s = t0.states.last()[j as int];
    assert(stands_one(v@[j as int], *table, h0, t0.opened[j as int], theirs(ops, t0.did, j as int), s));
    let mut x = v.remove(j);
    let ghost x0 = x;
    let got = call(&mut x, op, host);
    let ghost es = x.done(x0);
    proof {
        assert forall|m: int| 0 <= m < v@.len() implies (#[trigger] v@[m]).ok() && v@[m].handshake.index_table.id() == table.id() by {
            let k = if m < j { m } else { m + 1 };
            assert(v@[m] == v0[k]);
            assert(stands_one(v0[k], *table, h0, t0.opened[k], theirs(ops, t0.did, k), t0.states.last()[k]));
        }
    }
    let ghost post = x;
    part_all(&mut x, v, Ghost(table.id()));
    assert(x == post);
    let ghost t = Trace { opened: t0.opened, hosts: t0.hosts.push(*host), states: t0.states.push(t0.states.last().update(j as int, x.s())), did: t0.did.push(es),
        tunnels: t0.tunnels.push(v0.update(j as int, x)) };
    proof {
        assert forall|k: int| 0 <= k < v0.len() && k != j implies apart(x.s(), #[trigger] t0.states.last()[k]) by {
            assert(stands_one(v0[k], *table, h0, t0.opened[k], theirs(ops, t0.did, k), t0.states.last()[k]));
            let m = if k < j { k } else { k - 1 };
            assert(v@[m] == v0[k]);
        }
        fed_later(es, h0, *host);
        called_one(v0, *table, h0, *host, ops, t0, x, j as int, es, t);
    }
    v.insert(j, x);
    proof {
        assert(v@ =~= v0.update(j as int, x));
        assert(concrete_step(v0, v@, (j, op), got, es, h0, *host));
        assert(call_right(ops, g0.push(got), t, i));
    }
    (got, Ghost(t))
}

pub open spec fn journals<R: Rng>(v: Seq<Tunn<R>>) -> Seq<Seq<Event>> { v.map_values(|x: Tunn<R>| x.journal.events()) }

/// The places of the numbers on a page.
pub open spec fn places(page: Page) -> Seq<nat> { page.value().map_values(|x: (nat, u32)| x.0) }

/// At the end of the run the table is asked for its generator and its book: it knows every number.
#[verifier::spinoff_prover]
fn behind<R: Rng>(v: &Vec<Tunn<R>>, table: &IndexTable<R>, Tracked(receipt): Tracked<&mut Receipt>) -> (d: Ghost<Draws<R>>)
    requires
        old(receipt).id() == table.id().observation,
        table.id().pages == v@.len(),
        forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j]).journal.inv() && v@[j].journal.page@.id() == table.id().book && v@[j].journal.page@.key() == j,
    ensures draws_right(d@, table.id().before, journals(v@)),
        d@.places == Seq::new(v@.len(), |j: int| places(v@[j].journal.page@)),
        receipt.id() == table.id().observation, receipt@ == d@.dice.rolled(),
{
    let n = v.len();
    let tracked mut turn = Turn::begin();
    let (mut g, lock) = table.0.lock(Tracked(&mut turn));
    for j in 0..n
        invariant
            n == v@.len(), table.id().inv(g), v@.len() == table.id().pages,
            forall|k: int| 0 <= k < n ==> (#[trigger] v@[k]).journal.inv() && v@[k].journal.page@.id() == table.id().book && v@[k].journal.page@.key() == k,
            forall|k: int| 0 <= k < j ==> g.book@@[k] == (#[trigger] v@[k]).journal.page@.value(),
    {
        assert(v@[j as int].journal.inv());
        let x = &v[j];
        proof { x.journal.page.borrow().agree(g.book.borrow()); }
    }
    let ghost d = Draws { dice: g.rng, places: Seq::new(n as nat, |j: int| places(v@[j].journal.page@)) };
    proof { drawn(v@, table.id(), g.rng.rolled(), g.book@@, g.used@, d); }
    proof { g.observed.borrow_mut().update(receipt, g.rng.rolled()); }
    lock.unlock(g, Tracked(&mut turn));
    Ghost(d)
}

proof fn drawn<R: Rng>(v: Seq<Tunn<R>>, id: Tokens, given: Seq<u32>, b: Map<int, Seq<(nat, u32)>>, used: Set<u32>, d: Draws<R>)
    requires
        book_right(id, given, b, used), id.pages == v.len(), d.dice.rolled() == given, d.places == Seq::new(v.len(), |j: int| places(v[j].journal.page@)),
        forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j]).journal.numbered() && b[j] == v[j].journal.page@.value(),
    ensures draws_right(d, id.before, journals(v)),
{
    let all = journals(v);
    assert forall|j: int| 0 <= j < v.len() implies (#[trigger] d.places[j]).len() == indexes(all[j]).len() && d.places[j].len() == b[j].len() by { assert(v[j].journal.numbered()); }
    assert forall|j: int, i: int| 0 <= j < v.len() && 0 <= i < d.places[j].len() implies
        id.before.len() <= #[trigger] d.places[j][i] < given.len() && given[d.places[j][i] as int] == indexes(all[j])[i] && d.places[j][i] == b[j][i].0 by {
        assert(v[j].journal.numbered());
        assert(d.places[j].len() == b[j].len());
        assert(b[j][i].1 == indexes(all[j])[i]);
    }
    assert forall|n: int| id.before.len() <= n < given.len() implies #[trigger] accounted(given, d.places, n) by {
        assert(was_taken(b, n as nat, given[n]));
        let (p, i) = choose|p: int, i: int| b.contains_key(p) && 0 <= i < b[p].len() && (#[trigger] b[p][i]).0 <= n && b[p][i].1 == given[n];
        assert(d.places[p].len() == b[p].len());
        assert(d.places[p][i] == b[p][i].0);
    }
    assert forall|j: int, i: int, k: int, l: int| 0 <= j < v.len() && 0 <= i < d.places[j].len() && 0 <= k < v.len() && 0 <= l < d.places[k].len() && (j != k || i != l)
        implies #[trigger] d.places[j][i] != #[trigger] d.places[k][l] by {
        assert(d.places[j][i] == b[j][i].0 && d.places[k][l] == b[k][l].0);
    }
    assert forall|j: int, i: int, l: int| 0 <= j < v.len() && 0 <= i < l < d.places[j].len() implies #[trigger] d.places[j][i] < #[trigger] d.places[j][l] by {
        assert(d.places[j][i] == b[j][i].0 && d.places[j][l] == b[j][l].0);
    }
}

/// One call more: what the caller has chosen after it.
proof fn chosen_more<R: Rng>(setups: Seq<Setup<R>>, ops: Seq<(usize, Op)>, i: int, v0: Seq<Tunn<R>>, v: Seq<Tunn<R>>)
    requires
        0 <= i < ops.len(), v0.len() == setups.len(), forall|k: int| 0 <= k < v0.len() ==> (#[trigger] v0[k]).settings() == chosen(setups[k], ops.take(i), k),
        ops[i].0 < v0.len(), v == v0.update(ops[i].0 as int, v[ops[i].0 as int]), v[ops[i].0 as int].settings() == tuned(v0[ops[i].0 as int].settings(), ops[i].1),
    ensures forall|k: int| 0 <= k < v.len() ==> (#[trigger] v[k]).settings() == chosen(setups[k], ops.take(i + 1), k),
{
    hide(Tunn::settings);
    hide(tuned);
    assert(ops.take(i + 1).drop_last() =~= ops.take(i));
    assert forall|k: int| 0 <= k < v.len() implies (#[trigger] v[k]).settings() == chosen(setups[k], ops.take(i + 1), k) by {
        assert(v0[k].settings() == chosen(setups[k], ops.take(i), k));
    }
}

/// Every operation, in order, on its tunnel.
#[verifier::spinoff_prover]
fn make_all<R: Rng, H: Host>(
    v: &mut Vec<Tunn<R>>, table: &IndexTable<R>, host: &mut H, ops: Vec<(usize, Op)>, Ghost(setups): Ghost<Seq<Setup<R>>>, Ghost(first): Ghost<Trace<H, R>>,
) -> (r: (Vec<Got>, Ghost<Trace<H, R>>))
    requires
        old(v)@.len() == setups.len(), standing(old(v)@, *table, *old(host), ops@, first), first.did.len() == 0, first.states.len() == 1, first.hosts == seq![*old(host)],
        first.tunnels == seq![old(v)@], all_apart(first.states[0]), forall|k: int| 0 <= k < ops@.len() ==> (#[trigger] ops@[k]).0 < setups.len() && ip_sized(ops@[k].1),
        forall|j: int| 0 <= j < setups.len() ==> (#[trigger] old(v)@[j]).settings() == chosen(setups[j], seq![], j),
    ensures
        v@.len() == setups.len(), standing(v@, *table, *host, ops@, r.1@), run_right(ops@, r.0@, r.1@), r.1@.hosts.last() == *host,
        forall|k: int| 0 <= k <= ops@.len() ==> (#[trigger] r.1@.states[k]).len() == setups.len(),
        r.1@.opened == first.opened, r.1@.hosts[0] == first.hosts[0], r.1@.states[0] == first.states[0],
        concrete_run(ops@, r.0@, r.1@, v@), r.1@.tunnels[0] == old(v)@,
        forall|j: int| 0 <= j < setups.len() ==> (#[trigger] v@[j]).settings() == chosen(setups[j], ops@, j),
{
    hide(standing);
    hide(call_right);
    hide(concrete_run);
    hide(snapshot);
    hide(concrete_step);
    hide(all_apart);
    hide(ip_sized);
    hide(chosen);
    hide(tuned);
    hide(Tunn::settings);
    let ghost all = ops@;
    let mut ops = ops;
    let ghost mut t = first;
    assert(first.states[0].len() == setups.len()) by { reveal(standing); }
    let mut gots: Vec<Got> = Vec::new();
    proof {
        last_snapshot(v@, *table, *host, all, t);
        assert(concrete_run(all, gots@, t, v@)) by { reveal(concrete_run); }
    }
    let n = ops.len();
    assert(all.take(0) =~= seq![]);
    assert(ops@ =~= all.skip(0));
    for i in 0..n
        invariant
            n == all.len(), ops@ == all.skip(i as int), v@.len() == setups.len(), standing(v@, *table, *host, all, t), gots@.len() == i,
            forall|k: int| 0 <= k < all.len() ==> (#[trigger] all[k]).0 < setups.len() && ip_sized(all[k].1),
            t.opened == first.opened, t.did.len() == i, t.hosts.len() == i + 1, t.states.len() == i + 1, t.hosts.last() == *host,
            t.hosts[0] == first.hosts[0], t.states[0] == first.states[0],
            concrete_run(all, gots@, t, v@), t.tunnels[0] == old(v)@,
            forall|k: int| 0 <= k < i ==> #[trigger] call_right(all, gots@, t, k),
            forall|k: int| 0 <= k <= i ==> all_apart(#[trigger] t.states[k]),
            forall|k: int| 0 <= k <= i ==> (#[trigger] t.states[k]).len() == setups.len(),
            forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j]).settings() == chosen(setups[j], all.take(i as int), j),
    {
        let ghost (t0, g0, v0) = (t, gots@, v@);
        let (j, op) = ops.remove(0);
        assert((j, op) == all[i as int]);
        assert(ops@ =~= all.skip(i + 1));
        let (got, Ghost(u)) = turn(v, table, j, op, host, Ghost(all), Ghost(g0), Ghost(t0));
        gots.push(got);
        proof {
            t = u;
            right_more(all, g0, t0, got, t, i as int);
            last_snapshot(v@, *table, *host, all, t);
            concrete_more(all, g0, got, t0, t, v0, v@, i as int);
            assert(t.states.last().len() == setups.len()) by { reveal(standing); }
            assert forall|k: int| 0 <= k <= i + 1 implies (#[trigger] t.states[k]).len() == setups.len() by {
                if k <= i { assert(t.states[k] == t0.states[k]); }
            }
            chosen_more(setups, all, i as int, v0, v@);
        }
    }
    assert(all.take(n as int) =~= all);
    (gots, Ghost(t))
}

/// The run: the tunnels are opened, and every operation is made, in order, on its tunnel.
#[verifier::spinoff_prover]
pub(super) fn device<R: Rng, H: Host>(host: &mut H, indices: R, setups: Vec<Setup<R>>, ops: Vec<(usize, Op)>)
    -> (r: (Vec<Tunn<R>>, Vec<Got>, Ghost<Trace<H, R>>, Ghost<Draws<R>>, IndexTable<R>, Tracked<Receipt>))
    requires forall|k: int| 0 <= k < ops@.len() ==> (#[trigger] ops@[k]).0 < setups@.len() && ip_sized(ops@[k].1),
    ensures
        r.0@.len() == setups@.len(), r.2@.opened.len() == setups@.len(), run_right(ops@, r.1@, r.2@), r.2@.hosts.last() == *host,
        concrete_run(ops@, r.1@, r.2@, r.0@),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).handshake.last_rtt is None,
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).settings() == chosen(setups@[j], seq![], j),
        forall|k: int| 0 <= k <= ops@.len() ==> (#[trigger] r.2@.states[k]).len() == setups@.len(),
        old(host).clock() <= r.2@.hosts[0].clock(), r.2@.hosts[0].drawn() == old(host).drawn(),
        opened_right(setups@, setups@.len() as int, r.2@, *old(host), r.2@.hosts[0]),
        forall|j: int| 0 <= j < setups@.len() ==> logged((#[trigger] r.0@[j]).journal, r.2@.opened[j], theirs(ops@, r.2@.did, j)) && r.0@[j].s() == r.2@.states.last()[j],
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).ready(*host) && r.0@[j].settings() == chosen(setups@[j], ops@, j),
        draws_right(r.3@, indices.rolled(), journals(r.0@)),
        r.4.id().before == indices.rolled(), r.4.id().pages == setups@.len(),
        r.5@.id() == r.4.id().observation, r.5@@ == r.3@.dice.rolled(),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).handshake.index_table.id() == r.4.id()
            && r.0@[j].journal.page@.id() == r.4.id().book && r.0@[j].journal.page@.key() == j
            && r.3@.places[j] == places(r.0@[j].journal.page@),
{
    hide(Tunn::ok);
    hide(run);
    hide(legal);
    hide(outs);
    hide(logged);
    hide(fed);
    hide(draws_right);
    hide(opened_right);
    hide(chosen);
    hide(Tunn::settings);
    hide(run_right);
    hide(concrete_run);
    hide(all_apart);
    let ghost (setups0, all) = (setups@, ops@);
    let (table, Tracked(pages), Tracked(mut receipt)) = IndexTable::from_rng(indices, Ghost(setups0.len()));
    assert(free_pages(pages@, 0, setups0.len() as int)) by { assert(pages@ == blank(setups0.len())); }
    let (mut v, Ghost(first)) = open_all(host, &table, setups, Ghost(all), Tracked(pages));
    let (gots, Ghost(t)) = make_all(&mut v, &table, host, ops, Ghost(setups0), Ghost(first));
    proof {
        opened_same(setups0, setups0.len() as int, first, *old(host), first.hosts[0], t);
        assert forall|j: int| 0 <= j < v@.len() implies logged((#[trigger] v@[j]).journal, t.opened[j], theirs(all, t.did, j)) && v@[j].s() == t.states.last()[j]
            && v@[j].journal.inv() && v@[j].journal.page@.id() == table.id().book && v@[j].journal.page@.key() == j by {
            reveal(Tunn::ok);
            assert(stands_one(v@[j], table, *host, t.opened[j], theirs(all, t.did, j), t.states.last()[j]));
        }
    }
    let d = behind(&v, &table, Tracked(&mut receipt));
    proof {
        assert forall|j: int| 0 <= j < setups0.len() implies
            (#[trigger] v@[j]).handshake.index_table.id() == table.id() && v@[j].journal.page@.key() == j
            && d@.places[j] == places(v@[j].journal.page@) by {
            assert(stands_one(v@[j], table, *host, t.opened[j], theirs(all, t.did, j), t.states.last()[j]));
        }
    }
    (v, gots, Ghost(t), d, table, Tracked(receipt))
}

} // verus!
