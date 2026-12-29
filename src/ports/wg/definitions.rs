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
//! Unconditional equations for the port definitions in the audit surface.
//! Each right side is fixed here independently of the implementation. No
//! invariant or successful execution is a premise. For recursive functions
//! the equations cover the empty sequence and one unfolding.
//! See published.rs for the separate proofs of consequences for callers.
// [port, T11] [port, T18]
use vstd::prelude::*;
use vstd::rwlock::RwLockPredicate;
use vstd::set_lib::set_int_range;
use vstd::std_specs::hash::hash_set_wf;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_local::wf;
use crate::protocol::ghost_log_io::{recvd_gains, sent_gains};
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::messages::*;
use crate::protocol::WireGuard::safety::{holds, inv};
use crate::protocol::WireGuard::state::{self as model, *};
use super::contracts::*;
use super::errors::{why, WireGuardError};
use super::exec_bridge::always_safe;
use super::handshake::*;
use super::host::{horizon, only_looked, Host, Rng};
use super::index_table::*;
use super::journal::*;
use super::notes::*;
use super::packet::*;
use super::psk::PresharedKey;
use super::published::{attempt_at, attempt_kept, session_kept, was_shown, window_kept, within};
use super::ring::{self, behind, held, in_turn, index_in, is_one, named, next, present, searches, searched, turn_one, turn_two, Ring};
use super::run::*;
use super::session::{bit, word_of, ReceivingKeyCounterValidator, Session};
use super::time::{Duration, RangeInclusive};
use super::timers::*;
use super::tunn::*;
use super::x25519::{PublicKey, SharedSecret, StaticSecret};

verus! {

/// The host and generator traits have abstract observations. Check both adapters.
pub proof fn adapters<O: Outside, D: Dice, H: Host, R: Rng>(
    a: AsHost<O>, b: AsRng<D>, h: FromHost<H>, r: FromRng<R>, taken: Set<u32>,
)
    ensures
        a.clock() == a.0.read(), a.looks() == a.0.looked(),
        a.drawn() == a.0.secrets(), a.dates() == a.0.days(),
        b.misses(taken) == b.0.tries(taken), b.rolled() == b.0.gave(),
        h.read() == h.0.clock(), h.looked() == h.0.looks(),
        h.secrets() == h.0.drawn(), h.days() == h.0.dates(),
        r.tries(taken) == r.0.misses(taken), r.gave() == r.0.rolled(),
{
}

pub proof fn opening<R: Rng, H: Host>(x: Setup<R>, e: Event, h0: H, h1: H, setups: Seq<Setup<R>>, n: int, t: Trace<H, R>)
    ensures
        opens(x, e, h0, h1) == ({
            e matches Event::Open { id, wall, steady, zero } && {
                &&& id == (Identity { secret: x.secret@, public: public_of(x.secret@), peer: x.peer@, psk: match x.psk { Some(k) => k@, None => zeros(32) } })
                &&& h0.clock() <= steady <= zero <= h1.clock() && wall < horizon()
            }
        }),
        opened_right(setups, n, t, h0, h1) == ({
            &&& h1.looks() == h0.looks() + 2 * n
            &&& h1.dates().len() == h0.dates().len() + n && h1.dates().take(h0.dates().len() as int) == h0.dates()
            &&& forall|j: int| 0 <= j < n ==> opens(#[trigger] setups[j], t.opened[j], h0, h1) && t.states[0][j] == advance(initial(), t.opened[j])
                && t.opened[j]->wall == h1.dates()[h0.dates().len() + j]
        }),
{
}

pub proof fn choices<R: Rng>(s: Settings, op: Op, x: Setup<R>, ops: Seq<(usize, Op)>, j: int)
    ensures
        tuned(s, op) == ({
            match op {
                Op::SetKeepalive(seconds) => Settings { every: interval(seconds), ..s },
                Op::SetParams(params) => Settings { params, ..s },
                Op::SetPsk(shared) => Settings { shared, ..s },
                _ => s,
            }
        }),
        chosen(x, ops, j) == ({
            if ops.len() == 0 { Settings { every: interval(x.keepalive), params: TimerParams::usual(), shared: x.psk } } else {
                let s = chosen(x, ops.drop_last(), j);
                if ops.last().0 == j { tuned(s, ops.last().1) } else { s }
            }
        }),
{
}

pub proof fn calls<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, k: int)
    ensures
        call_right(ops, gots, t, k) == ({
            let (j, op) = ops[k];
            let s = t.states[k][j as int];
            &&& answers(s, op, t.did[k], gots[k]) && legal(s, t.did[k])
            &&& fed(t.did[k], t.hosts[k], t.hosts[k + 1])
            &&& t.states[k + 1] == t.states[k].update(j as int, run(s, t.did[k]))
        }),
        run_right(ops, gots, t) == ({
            &&& gots.len() == ops.len() && t.did.len() == ops.len() && t.hosts.len() == ops.len() + 1 && t.states.len() == ops.len() + 1
            &&& forall|k: int| 0 <= k < ops.len() ==> #[trigger] call_right(ops, gots, t, k)
            &&& forall|k: int| 0 <= k <= ops.len() ==> all_apart(#[trigger] t.states[k])
        }),
{
}

pub proof fn concrete_rows<R: Rng, H: Host>(v: Seq<Tunn<R>>, states: Seq<State>, h: H, ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>)
    ensures
        snapshot(v, states, h) == ({
            &&& v.len() == states.len()
            &&& forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j]).ready(h) && v[j].s() == states[j]
        }),
        concrete_run(ops, gots, t, v) == ({
            &&& t.tunnels.len() == gots.len() + 1 && t.tunnels.last() == v
            &&& forall|k: int| 0 <= k <= gots.len() ==> #[trigger] snapshot(t.tunnels[k], t.states[k], t.hosts[k])
            &&& forall|k: int| 0 <= k < gots.len() ==>
                #[trigger] concrete_step(t.tunnels[k], t.tunnels[k + 1], ops[k], gots[k], t.did[k], t.hosts[k], t.hosts[k + 1])
        }),
{
}

pub proof fn concrete_call<R: Rng, H: Host>(v: Seq<Tunn<R>>, w: Seq<Tunn<R>>, request: (usize, Op), got: Got, es: Seq<Event>, h0: H, h1: H)
    ensures
        concrete_step(v, w, request, got, es, h0, h1) == ({
            let (j, op) = (request.0 as int, request.1);
            let (a, b) = (v[j], w[j]);
            &&& j < v.len() && w == v.update(j, b)
            &&& b.went(a, h0, h1) && b.done(a) == es && b.settings() == tuned(a.settings(), op)
            &&& got matches Got::Handled(TunnResult::Err(_)) ==> b == (Tunn { journal: b.journal, ..a })
            &&& if op is Incoming { b.moves_on(a, es[0], h1.clock()) } else { b.stays(a) }
        }),
{
}

pub proof fn actions<R: Rng>(ops: Seq<(usize, Op)>, did: Seq<Seq<Event>>, j: int, v: Seq<Tunn<R>>)
    ensures
        theirs(ops, did, j) == ({
            if did.len() == 0 { seq![] } else {
                let before = theirs(ops, did.drop_last(), j);
                if ops[did.len() - 1].0 == j { before + did.last() } else { before }
            }
        }),
        journals(v) == (v.map_values(|x: Tunn<R>| x.journal.events())),
{
}

pub proof fn log_binding(j: Journal, opened: Event, es: Seq<Event>, l: Seq<Entry<T>>)
    ensures
        logged(j, opened, es) == ({
            &&& j.inv() && j.events() == seq![opened] + es && legal(advance(initial(), opened), es) && can(initial(), opened)
            &&& j.state() == run(advance(initial(), opened), es)
            &&& j.input@@ == ins(seq![opened] + es) && j.output@@ == outs(advance(initial(), opened), es)
        }),
        always_safe(l) == (forall|i: int| 0 <= i < trace_of::<T>(l).len() ==> holds(#[trigger] trace_of::<T>(l)[i])),
{
}

pub proof fn separation(s: State, k: u32, a: State, b: State, v: Seq<State>)
    ensures
        uses(s, k) == (s.sessions.contains_key(k) || s.pending.contains_key(k)),
        apart(a, b) == (forall|k: u32| !(#[trigger] uses(a, k) && uses(b, k))),
        all_apart(v) == (forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && i != j ==> apart(#[trigger] v[i], #[trigger] v[j])),
{
}

pub proof fn allocation<R: Rng>(given: Seq<u32>, places: Seq<Seq<nat>>, n: int, d: Draws<R>, before: Seq<u32>, all: Seq<Seq<Event>>)
    ensures
        accounted(given, places, n) == (exists|j: int, i: int| 0 <= j < places.len() && 0 <= i < places[j].len() && #[trigger] places[j][i] <= n && given[places[j][i] as int] == given[n]),
        draws_right(d, before, all) == ({
            let given = d.dice.rolled();
            &&& before.len() <= given.len() && given.take(before.len() as int) == before && d.places.len() == all.len()
            &&& forall|j: int| 0 <= j < all.len() ==> (#[trigger] d.places[j]).len() == indexes(all[j]).len()
            &&& forall|j: int, i: int| 0 <= j < all.len() && 0 <= i < d.places[j].len() ==>
                before.len() <= #[trigger] d.places[j][i] < given.len() && given[d.places[j][i] as int] == indexes(all[j])[i]
            &&& forall|j: int, i: int, k: int, l: int| 0 <= j < all.len() && 0 <= i < d.places[j].len() && 0 <= k < all.len() && 0 <= l < d.places[k].len() && (j != k || i != l)
                ==> #[trigger] d.places[j][i] != #[trigger] d.places[k][l]
            &&& forall|j: int, i: int, l: int| 0 <= j < all.len() && 0 <= i < l < d.places[j].len() ==> #[trigger] d.places[j][i] < #[trigger] d.places[j][l]
            &&& forall|n: int| before.len() <= n < given.len() ==> #[trigger] accounted(given, d.places, n)
        }),
{
}

pub proof fn answers_for_calls(op: Op, s: State, es: Seq<Event>, got: Got)
    ensures
        ip_sized(op) == (op matches Op::Outgoing { packet, mtu } ==> packet@.len() <= 0xffff),
        answers(s, op, es, got) == ({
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
        }),
{
}

pub proof fn projection(l: Log)
    ensures
        rx(l) == ({
            if l.len() == 0 { seq![] } else {
                let h = rx(l.drop_last());
                match l.last() { Entry::Recv(_, Msg::In(b)) => h.push(b), _ => h }
            }
        }),
        tx(l) == ({
            if l.len() == 0 { seq![] } else {
                let h = tx(l.drop_last());
                match l.last() { Entry::Send(_, m) => h.push(m), _ => h }
            }
        }),
        events(l) == ({
            if l.len() == 0 { seq![] } else {
                let h = events(l.drop_last());
                match l.last() { Entry::Close(e) => h.push(e), _ => h }
            }
        }),
{
}

pub proof fn replay_actions(s: State, es: Seq<Event>)
    ensures
        run(s, es) == (if es.len() == 0 { s } else { advance(run(s, es.drop_last()), es.last()) }),
        legal(s, es) == (es.len() == 0 || legal(s, es.drop_last()) && can(run(s, es.drop_last()), es.last())),
        outs(s, es) == (if es.len() == 0 { seq![] } else { outs(s, es.drop_last()) + outputs(run(s, es.drop_last()), es.last()) }),
        ins(es) == (es.map_values(|e: Event| inputs(e))),
        led_to(es, s) == (s == run(initial(), es)),
{
    reveal(led_to);
}

pub proof fn allocations(e: Event, es: Seq<Event>)
    ensures
        index_of(e) == ({
            match e {
                Event::Initiate { index, secret, reading, lost } => seq![index],
                Event::Respond { m, index, secret, lost, gone } => seq![index],
                _ => seq![],
            }
        }),
        indexes(es) == (if es.len() == 0 { seq![] } else { indexes(es.drop_last()) + index_of(es.last()) }),
{
}

pub proof fn journal_state(j: Journal)
    ensures
        j.state() == replay::<T>(j.log@@),
        j.events() == events(j.log@@),
        j.io_ok() == ({
            &&& j.received@@ == rx(j.log@@)
            &&& j.input@@ == j.received@@
            &&& j.sent@@ == tx(j.log@@)
            &&& j.output@@ == j.sent@@
        }),
        j.numbered() == ({
            let v = indexes(j.events());
            j.page@.value().len() == v.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] j.page@.value()[i]).1 == v[i]
        }),
{
}

pub proof fn journal_invariant(j: Journal)
    ensures
        j.inv() == (j.kept() && j.numbered()),
        j.kept() == ({
            &&& j.log@.start() == initial()
            &&& log_inv::<T>(j.log@@, ())
            &&& valid::<T>(j.log@@)
            &&& wf::<T>(j.log@@)
            &&& j.io_ok()
            &&& fully_closed::<T>(j.log@@)
            &&& j.log@.perm() is None
            &&& inv(j.state())
            &&& led_to(j.events(), j.state())
        }),
{
}

pub proof fn log_growth(j: Journal, old: Journal, es: Seq<Event>)
    ensures
        j.since(old) == (j.events().skip(old.events().len() as int)),
        j.did(old, es) == (j.inv() && j.grew(old, es)),
        j.grew(old, es) == ({
            &&& j.page@.id() == old.page@.id() && j.page@.key() == old.page@.key()
            &&& j.events() == old.events() + es && j.since(old) == es
            &&& j.state() == run(old.state(), es) && legal(old.state(), es)
            &&& recvd_gains(old.received@@, j.received@@, ins(es))
            &&& sent_gains(old.sent@@, j.sent@@, outs(old.state(), es))
            &&& log_grows::<T>(old.log@@, j.log@@)
        }),
{
}

pub proof fn table_invariant<R: Rng>(id: Tokens, t: Table<R>, rolled: Seq<u32>, b: Map<int, Seq<(nat, u32)>>, used: Set<u32>, n: nat, v: u32)
    ensures
        id.inv(t) == ({
            &&& id.searching(t)
            &&& t.rng.rolled() == t.observed@@ || exists|p: int, i: int| 0 <= p < id.pages
                && 0 <= i < t.book@@[p].len() && (#[trigger] t.book@@[p][i]).0 >= t.observed@@.len()
        }),
        id.searching(t) == ({
            &&& t.tokens@.id() == id.used && t.tokens@@ == t.used@ && hash_set_wf(&t.used)
            &&& t.book@.id() == id.book && book_right(id, t.rng.rolled(), t.book@@, t.used@)
            &&& t.observed@.id() == id.observation && t.observed@@.len() <= t.rng.rolled().len()
        }),
        book_right(id, rolled, b, used) == ({
            &&& id.before.len() <= rolled.len() && rolled.take(id.before.len() as int) == id.before
            &&& forall|p: int| #[trigger] b.contains_key(p) <==> 0 <= p < id.pages
            &&& forall|p: int, i: int| 0 <= p < id.pages && 0 <= i < b[p].len() ==> id.before.len() <= (#[trigger] b[p][i]).0 < rolled.len() && rolled[b[p][i].0 as int] == b[p][i].1
            &&& forall|p: int, i: int, q: int, l: int| 0 <= p < id.pages && 0 <= i < b[p].len() && 0 <= q < id.pages && 0 <= l < b[q].len() && (p != q || i != l)
                ==> (#[trigger] b[p][i]).0 != (#[trigger] b[q][l]).0
            &&& forall|p: int, i: int, l: int| 0 <= p < id.pages && 0 <= i < l < b[p].len() ==> (#[trigger] b[p][i]).0 < (#[trigger] b[p][l]).0
            &&& forall|n: int| id.before.len() <= n < rolled.len() ==> was_taken(b, n as nat, #[trigger] rolled[n])
            &&& forall|v: u32| #[trigger] used.contains(v) ==> was_taken(b, rolled.len(), v)
        }),
        was_taken(b, n, v) == (exists|p: int, i: int| b.contains_key(p) && 0 <= i < b[p].len() && (#[trigger] b[p][i]).0 <= n && b[p][i].1 == v),
{
}

pub proof fn reservation<R: Rng>(index: Index<R>, table: IndexTable<R>, a: Page, b: Page, v: u32, pages: nat)
    ensures
        index.wf() == (index.token@@ == index.value && index.token@.id() == index.table.id().used),
        table.id() == table.0.pred(),
        drew(a, b, v) == ({
            &&& b.id() == a.id() && b.key() == a.key()
            &&& b.value().len() == a.value().len() + 1 && b.value().drop_last() == a.value() && b.value().last().1 == v
        }),
        blank(pages) == (Map::new(set_int_range(0, pages as int), |p: int| Seq::<(nat, u32)>::empty())),
        places(a) == a.value().map_values(|x: (nat, u32)| x.0),
{
}

pub proof fn host_reads<H: Host>(a: H, b: H, n: nat, es: Seq<Event>, before: H, after: H)
    ensures
        horizon() == (0x2000_0000_0000_0000 * 1_000_000_000),
        only_looked(a, b, n) == (a.clock() <= b.clock() && b.looks() <= a.looks() + n && b.drawn() == a.drawn() && b.dates() == a.dates()),
        secrets(es) == ({
            if es.len() == 0 { seq![] } else {
                match es.last() {
                    Event::Initiate { index, secret, reading, lost } => secrets(es.drop_last()).push(secret),
                    Event::Respond { m, index, secret, lost, gone } => secrets(es.drop_last()).push(secret),
                    _ => secrets(es.drop_last()),
                }
            }
        }),
        fed(es, before, after) == ({
            &&& before.clock() <= after.clock() && after.looks() <= before.looks() + 2 * es.len()
            &&& after.drawn() == before.drawn() + secrets(es) && after.dates() == before.dates()
            &&& forall|k: int| 0 <= k < es.len() ==> (reading_of(#[trigger] es[k]) matches Some(r) ==> before.clock() <= r <= after.clock())
            &&& forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k] is Initiate ==> es[k]->Initiate_reading < horizon())
        }),
{
}

pub proof fn sending(s: State, e: Event, r: Option<WgKind>, es: Seq<Event>, from: From)
    ensures
        sends(s, e, r) == (r matches Some(p) && outputs(s, e) == seq![Msg::Net(p@)]),
        initiates(s, es, r) == ({
            let n = if s.gave_up { 1int } else { 0 };
            &&& es.len() == n + 1 && (s.gave_up ==> es[0] is Restart)
            &&& es[n] is Initiate && sends(run(s, es.take(n)), es[n], r)
        }),
        asks(s, es, r) == (if s.trying is Some { es.len() == 0 && r is None } else { initiates(s, es, r) }),
        sent_or_waits(s, from, es, r) == ({
            if can_send(s) { es == seq![Event::Send { from }] && sends(s, es[0], r) } else {
                es.len() > 0 && es[0] == (Event::Wait { from }) && asks(advance(s, es[0]), es.skip(1), r)
            }
        }),
{
}

pub proof fn timer_result(s: State, es: Seq<Event>, r: Result<Option<WgKind>, WireGuardError>)
    ensures
        timers_ran(s, es, r) == ({
            &&& es.len() > 0 && es[0] is Clock
            &&& {
                let t = advance(s, es[0]);
                if t.gave_up {
                    r == Err::<Option<WgKind>, WireGuardError>(WireGuardError::ConnectionExpired) && if s.gave_up { es.len() == 1 } else { es.len() == 2 && es[1] is Restart }
                } else {
                    r matches Ok(p) && (es.len() == 1 && p is None || initiates(t, es.skip(1), p) || sent_or_waits(t, From::Timer, es.skip(1), p))
                }
            }
        }),
{
}

pub proof fn receiving(s: State, w: Wire, es: Seq<Event>, r: TunnResult, e: Event)
    ensures
        took(s, w, es, r) == ({
            &&& es.len() == 1 && given(r) == outputs(s, es[0])
            &&& if objection(s, w) is Some { es[0] == (Event::Refuse { m: w }) && r is Err } else { takes(w, es[0]) && !(r is Err) }
        }),
        takes(w, e) == ({
            match e {
                Event::Respond { m, index, secret, lost, gone } => w == Wire::Initiation(m),
                Event::Complete { m, gone } => w == Wire::Response(m),
                Event::Cookie { m } => w == Wire::CookieReply(m),
                Event::Deliver { m } => w == Wire::Data(m),
                _ => false,
            }
        }),
        given(r) == ({
            match r {
                TunnResult::Done => seq![],
                TunnResult::Err(e) => match why(e) { Some(y) => seq![Msg::Refused(y)], None => seq![] },
                TunnResult::WriteToNetwork(p) => seq![Msg::Net(p@)],
                TunnResult::WriteToTunnel(p) => seq![Msg::Tun(p@)],
            }
        }),
{
}

pub proof fn errors(e: WireGuardError)
    ensures
        why(e) == ({
            match e {
                WireGuardError::InvalidAeadTag => Some(Why::Forged),
                WireGuardError::WrongKey => Some(Why::WrongKey),
                WireGuardError::WrongTai64nTimestamp => Some(Why::Replayed),
                WireGuardError::UnexpectedPacket => Some(Why::Unexpected),
                WireGuardError::WrongIndex => Some(Why::WrongIndex),
                WireGuardError::InvalidPacket => Some(Why::Malformed),
                WireGuardError::NoCurrentSession => Some(Why::NoSession),
                WireGuardError::ConnectionExpired => Some(Why::Spent),
                WireGuardError::InvalidCounter => Some(Why::TooOld),
                WireGuardError::DuplicateCounter => Some(Why::Repeated),
                _ => None,
            }
        }),
{
}

pub proof fn wire_packets(init: WgHandshakeInit, resp: WgHandshakeResp, cookie: WgCookieReply, data: WgData, kind: WgKind)
    ensures
        init@ == ({
            Initiation {
                sender: init.sender_idx, ephemeral: init.unencrypted_ephemeral@, statik: init.encrypted_static@, stamp: init.timestamp@,
                mac1: init.mac1@, mac2: init.mac2@,
            }
        }),
        resp@ == ({
            Response {
                sender: resp.sender_idx, receiver: resp.receiver_idx, ephemeral: resp.unencrypted_ephemeral@, empty: resp.encrypted_nothing@,
                mac1: resp.mac1@, mac2: resp.mac2@,
            }
        }),
        cookie@ == (CookieReply { receiver: cookie.receiver_idx, nonce: cookie.nonce@, cookie: cookie.encrypted_cookie@ }),
        data@ == (Data { receiver: data.header.receiver_idx, counter: data.header.counter, packet: data.encrypted_encapsulated_packet_and_tag@ }),
        kind@ == ({
            match kind {
                WgKind::HandshakeInit(p) => Wire::Initiation(p@),
                WgKind::HandshakeResp(p) => Wire::Response(p@),
                WgKind::CookieReply(p) => Wire::CookieReply(p@),
                WgKind::Data(p) => Wire::Data(p@),
            }
        }),
{
}

pub proof fn plaintext(p: Packet, q: Seq<Packet>, secret: StaticSecret, public: PublicKey, psk: PresharedKey, shared: SharedSecret)
    ensures
        p@ == p.buf@,
        octets(q) == (q.map_values(|p: Packet| p@)),
        secret@ == secret.0@,
        public@ == public.0@,
        psk@ == psk.0@,
        shared@ == shared.0@,
{
}

pub proof fn tunnel_state<R: Rng>(t: Tunn<R>)
    ensures
        t.state() == ({
            State {
                open: true,
                id: t.handshake.id(),
                wall: t.handshake.stamper.duration_at_start as nat,
                steady: t.handshake.stamper.instant_at_start.t as nat,
                zero: t.timers.time_started.t as nat,
                clock: t.timers.at(TimeCurrent),
                seen: t.s().seen,
                latest: t.handshake.latest(),
                pending: t.handshake.pending(),
                trying: t.handshake.trying(),
                began: t.timers.at(TimeLastHandshakeStarted),
                sessions: t.s().sessions,
                current: index_in(t.sessions@, t.current as int % 8),
                made: t.s().made,
                established: t.timers.at(TimeSessionEstablished),
                gave_up: t.handshake.state is Expired,
                asked: t.handshake.cookies.asked(),
                cookie: t.handshake.cookies.cookie(),
                cookie_at: t.timers.at(TimeCookieReceived),
                waiting: octets(t.packet_queue@),
                past: t.s().past,
            }
        }),
        t.s() == t.journal.state(),
        t.settings() == (Settings { every: t.timers.persistent_keepalive, params: t.timers.params, shared: t.handshake.params.preshared_key }),
{
}

pub proof fn coupling<R: Rng>(t: Tunn<R>, m: Map<u32, model::Session>, made: nat)
    ensures
        t.state_match() == ({
            &&& t.s() == t.state()
            &&& t.ring_ok(t.s().sessions) && t.turn_ok(t.s().sessions, t.s().made)
        }),
        t.ring_ok(m) == (held(t.sessions@, t.timers.session_timers@, t.handshake.index_table.id(), m)),
        t.turn_ok(m, made) == (in_turn(t.sessions@, m, t.session_counter as int % 8, made) && ring::searches(t.session_counter, made)),
        t.notes_ok() == (counted(t.tx_bytes, t.rx_bytes, t.journal.events(), t.journal.sent@@) && times_of(t.timers, shown_times(t.journal.events()))),
{
}

pub proof fn readiness<R: Rng, H: Host>(t: Tunn<R>, host: H, from: From)
    ensures
        t.wf() == ({
            &&& t.handshake.wf() && t.timers.wf() && t.current < 8
            &&& !t.turn@.holds() && t.journal.page@.id() == t.handshake.index_table.id().book
            &&& forall|i: int| 0 <= i < t.packet_queue@.len() ==> (#[trigger] t.packet_queue@[i])@.len() <= 0xffff
        }),
        t.ok() == (t.journal.inv() && t.wf() && t.state_match() && t.notes_ok()),
        t.ready(host) == (t.ok() && t.s().seen <= host.clock() && t.handshake.timely(host.clock())),
        t.taking(from) == ({
            &&& t.journal.inv() && t.wf()
            &&& t.s() == (State { waiting: t.s().waiting, ..t.state() }) && rest(t.s(), from) == t.state().waiting
            &&& t.ring_ok(t.s().sessions) && t.turn_ok(t.s().sessions, t.s().made)
            &&& from is Queue ==> t.s().waiting.len() > 0
            &&& t.notes_ok()
        }),
{
}

pub proof fn call_boundary<R: Rng, H: Host>(t: Tunn<R>, old: Tunn<R>, h0: H, h1: H)
    ensures
        t.done(old) == t.journal.since(old.journal),
        t.ran(old, h0, h1) == (t.went(old, h0, h1) && t.settings() == old.settings()),
        t.went(old, h0, h1) == ({
            &&& t.journal.did(old.journal, t.done(old))
            &&& fed(t.done(old), h0, h1)
            &&& t.handshake.index_table.id() == old.handshake.index_table.id() && t.handshake.tried(old.handshake, h1.clock(), t.done(old))
        }),
{
}

pub proof fn statistics<R: Rng>(t: Tunn<R>, old: Tunn<R>, e: Event, now: nat)
    ensures
        t.stays(old) == (t.session_counter == old.session_counter && t.handshake.last_rtt == old.handshake.last_rtt),
        t.moves_on(old, e, now) == ({
            &&& t.session_counter == if e is Respond || e is Complete { ring::searched(old.session_counter, old.current) } else { old.session_counter }
            &&& t.handshake.last_rtt == match e {
                Event::Complete { m, gone } => Some(round_trip(old.handshake.sent_at(m.receiver), now)),
                _ => old.handshake.last_rtt,
            }
        }),
{
}

pub proof fn identity(params: NoiseParams, stamper: TimeStamper, stamp: Tai64N)
    ensures
        params.id() == ({
            Identity {
                secret: params.static_private@, public: params.static_public@, peer: params.peer_static_public@,
                psk: match params.preshared_key { Some(k) => k@, None => zeros(32) },
            }
        }),
        params.wf() == ({
            &&& params.static_public@ == public_of(params.static_private@)
            &&& params.static_shared@ == dh(params.static_private@, params.peer_static_public@)
            &&& params.sending_mac1_key@ == hash(label_mac1() + params.peer_static_public@)
        }),
        stamper.wf() == (stamper.duration_at_start < horizon()),
        stamp.num() == (stamp.secs as nat * 0x1_0000_0000 + stamp.nano as nat),
{
}

pub proof fn cookies(c: Cookies)
    ensures
        c.asked() == (match c.last_mac1 { Some(m) => Some((c.index, m@)), None => None }),
        c.cookie() == (match c.write_cookie { Some(c) => Some(c@), None => None }),
{
}

pub proof fn attempt<R: Rng>(a: HandshakeState<R>, from: nat, to: nat, table: IndexTable<R>)
    ensures
        a.sent() == ({
            match a {
                HandshakeState::InitSent(s) => Some((s.local_index.value,
                    Pending { secret: s.ephemeral_private@, at: Transcript { hash: s.hash@, chain: s.chaining_key@ } })),
                _ => None,
            }
        }),
        a.sent_between(from, to) == (a matches HandshakeState::InitSent(s) ==> from <= s.time_sent.t <= to),
        a.wf(table) == ({
            &&& !(a is InitReceived)
            &&& a matches HandshakeState::InitSent(s) ==> s.local_index.wf() && s.local_index.table.id() == table.id()
        }),
{
}

pub proof fn handshake<R: Rng>(h: Handshake<R>)
    ensures
        h.id() == h.params.id(),
        h.latest() == h.last_handshake_timestamp.num(),
        h.pending() == ({
            let older = match h.previous.sent() { Some((i, p)) => Map::<u32, Pending>::empty().insert(i, p), None => Map::empty() };
            match h.state.sent() { Some((i, p)) => older.insert(i, p), None => older }
        }),
        h.trying() == (match h.state.sent() { Some((i, _)) => Some(i), None => None }),
        h.wf() == ({
            &&& h.params.wf() && h.stamper.wf()
            &&& h.state.wf(h.index_table) && h.previous.wf(h.index_table) && (h.cookies.last_mac1 is None ==> h.cookies.index == 0)
            &&& h.state.sent() matches Some((i, _)) ==> (h.previous.sent() matches Some((j, _)) ==> i != j)
        }),
{
}

pub proof fn attempt_times<R: Rng>(h: Handshake<R>, old: Handshake<R>, now: nat, es: Seq<Event>, i: u32, sent: nat)
    ensures
        h.tried(old, now, es) == ({
            if es.len() > 0 && es.last() is Initiate {
                let i = es.last()->Initiate_index;
                &&& h.state is InitSent && h.state->InitSent_0.local_index.value == i && old.apart(i)
                &&& h.state->InitSent_0.time_sent.t == now
                &&& h.previous == old.state
            } else {
                &&& h.state is InitSent ==> h.state == old.state
                &&& h.previous is InitSent ==> h.previous == old.previous || h.previous == old.state
            }
        }),
        h.timely(now) == ({
            let first = h.stamper.instant_at_start.t;
            &&& first <= now && h.state.sent_between(first as nat, now) && h.previous.sent_between(first as nat, now)
            &&& h.last_rtt matches Some(ms) ==> ms * 1_000_000 <= now - first
        }),
        h.sent_at(i) == (if h.trying() == Some(i) { h.state->InitSent_0.time_sent.t as nat } else { h.previous->InitSent_0.time_sent.t as nat }),
        h.apart(i) == ({
            &&& h.state.sent() matches Some((j, _)) ==> i != j
            &&& h.previous.sent() matches Some((j, _)) ==> i != j
        }),
        round_trip(sent, now) == ((elapsed(now, sent, 0) / 1_000_000 % 0x1_0000_0000) as u32),
{
}

pub proof fn sessions<R: Rng>(s: Session<R>, x: model::Session, w: ReceivingKeyCounterValidator, got: Set<nat>, next: nat, b: Seq<u64>, k: int)
    ensures
        s.is(x) == ({
            &&& s.receiving_index.wf()
            &&& s.sending_index == x.peer && s.receiver@ == x.recv && s.sender@ == x.send
            &&& s.sending_key_counter == x.sent
            &&& s.receiving_key_counter.is(x.got, x.next)
        }),
        w.is(got, next) == ({
            &&& w.next == next && next <= message_limit()
            &&& w.receive_cnt == got.len()
            &&& forall|c: nat| #[trigger] got.contains(c) ==> c < next
            &&& forall|c: nat| c < next && next <= c + 8192 ==> bit(w.bitmap@, c as int) == #[trigger] got.contains(c)
            &&& forall|k: int| next <= k < 8192 ==> !#[trigger] bit(w.bitmap@, k)
        }),
        bit(b, k) == ((b[word_of(k)] >> ((k % 64) as u64)) & 1 == 1),
        word_of(k) == ((k % 8192) / 64),
{
}

pub proof fn slots<R: Rng>(
    o: Option<Session<R>>,
    k: u32,
    v: Ring<R>,
    slot: int,
    t: Seq<u128>,
    table: Tokens,
    m: Map<u32, model::Session>,
    x: Session<R>,
    since: nat,
)
    ensures
        named(o, k) == (o matches Some(x) && x.receiving_index.value == k),
        index_in(v, slot) == (match v[slot] { Some(x) => Some(x.receiving_index.value), None => None }),
        present(v, k) == (exists|i: int| 0 <= i < 8 && named(#[trigger] v[i], k)),
        held(v, t, table, m) == ({
            &&& v.len() == 8 && t.len() == 8
            &&& forall|i: int| 0 <= i < 8 ==> ((#[trigger] v[i]) matches Some(x) ==> is_one(x, t[i] as nat, table, m))
            &&& forall|k: u32| #[trigger] m.contains_key(k) ==> present(v, k)
            &&& forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && i != j ==> ((#[trigger] v[i]) matches Some(x) ==> !named(#[trigger] v[j], x.receiving_index.value))
        }),
        is_one(x, since, table, m) == ({
            let k = x.receiving_index.value;
            x.receiving_index.table.id() == table && m.contains_key(k) && x.is(m[k]) && m[k].since == since
        }),
{
}

pub proof fn search(n: usize, current: usize, made: nat, at: int, i: int)
    ensures
        next(n) == (if n == usize::MAX { 0 } else { (n + 1) as usize }),
        searched(n, current) == (if n as int % 8 == current as int % 8 { next(next(n)) } else { next(n) }),
        searches(n, made) == (n <= 2 * made && (2 * made <= usize::MAX ==> made <= n)),
        behind(at, i) == ((at - 1 - i) % 8),
{
}

pub proof fn rotation<R: Rng>(a: Option<Session<R>>, m: Map<u32, model::Session>, d: int, made: nat, b: Option<Session<R>>, v: Ring<R>, at: int)
    ensures
        turn_one(a, m, d, made) == (a matches Some(x) ==> m[x.receiving_index.value].nth + (d + 1) / 2 < made),
        turn_two(a, b, m) == (a matches Some(x) ==> (b matches Some(y) ==> m[x.receiving_index.value].nth < m[y.receiving_index.value].nth || m[y.receiving_index.value].confirmed)),
        in_turn(v, m, at, made) == ({
            &&& forall|i: int| 0 <= i < 8 ==> turn_one(#[trigger] v[i], m, behind(at, i), made)
            &&& forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && behind(at, i) > behind(at, j) ==> turn_two(#[trigger] v[i], #[trigger] v[j], m)
        }),
{
}

pub proof fn timer_slots(name: TimerName, t: Timers, range: RangeInclusive, d: Duration)
    ensures
        name.at() == ({
            match name {
                TimeCurrent => 0int, TimeSessionEstablished => 1, TimeLastHandshakeStarted => 2, TimeLastPacketReceived => 3, TimeLastPacketSent => 4,
                TimeLastDataPacketReceived => 5, TimeLastDataPacketSent => 6, TimeCookieReceived => 7, TimePersistentKeepalive => 8,
            }
        }),
        t.at(name) == (t.timers@[name.at()] as nat),
        t.wf() == ({
            &&& forall|i: int| 0 <= i < 9 ==> #[trigger] t.timers@[i] <= t.timers@[0]
            &&& forall|i: int| 0 <= i < 8 ==> #[trigger] t.session_timers@[i] <= t.timers@[0]
            &&& t.want_keepalive matches Some(due) ==> due <= t.timers@[0]
            &&& t.want_handshake matches Some(due) ==> due <= t.timers@[0]
            &&& t.drawn()
        }),
        t.drawn() == ({
            &&& t.params.keepalive_timeout.has(t.keepalive_timeout) && t.params.new_handshake_timeout.has(t.new_handshake_timeout)
            &&& t.params.rekey_timeout.has(t.rekey_timeout) && t.params.rekey_after_time.has(t.rekey_after_time)
        }),
        range.has(d) == (range.start <= d <= range.end || range.end <= d <= range.start),
{
}

pub proof fn tuning(seconds: Option<u16>, t: Timers)
    ensures
        TimerParams::usual() == ({
            TimerParams {
                keepalive_timeout: RangeInclusive { start: 10_000_000_000, end: 10_000_000_000 },
                new_handshake_timeout: RangeInclusive { start: 15_000_000_000, end: 15_333_000_000 },
                rekey_timeout: RangeInclusive { start: 5_000_000_000, end: 5_333_000_000 },
                rekey_after_time: RangeInclusive { start: 120_000_000_000, end: 120_000_000_000 },
            }
        }),
        interval(seconds) == (match seconds { Some(s) => if s > 0 { Some((s as nat * 1_000_000_000) as u128) } else { None }, None => None }),
        t.set_to(seconds) == (t.persistent_keepalive == interval(seconds)),
{
}

pub proof fn timer_readings(es: Seq<Event>, t: Timers, v: Set<nat>)
    ensures
        shown_times(es) == (if es.len() == 0 { Set::empty().insert(0) } else { shown_times(es.drop_last()).insert(run(initial(), es).clock) }),
        times_of(t, v) == ({
            &&& v.contains(0)
            &&& forall|i: int| 0 <= i < 9 ==> v.contains(#[trigger] t.timers@[i] as nat)
            &&& forall|i: int| 0 <= i < 8 ==> v.contains(#[trigger] t.session_timers@[i] as nat)
            &&& t.want_keepalive matches Some(x) ==> v.contains(x as nat)
            &&& t.want_handshake matches Some(x) ==> v.contains(x as nat)
        }),
{
    reveal(shown_times);
    reveal(times_of);
}

pub proof fn counters(a: usize, n: nat, tx: usize, rx: usize, es: Seq<Event>, sent: Seq<Msg>)
    ensures
        turnover() == (usize::MAX + 1),
        wraps(a, n) == (a == n as int % turnover()),
        counted(tx, rx, es, sent) == (wraps(tx, octets_out(sent)) && wraps(rx, octets_shaken(es) + octets_got(sent))),
{
    reveal(counted);
}

pub proof fn octet_sums(w: Wire, v: Seq<Msg>, es: Seq<Event>, e: Event)
    ensures
        wire_len(w) == (match w { Wire::Initiation(_) => 148, Wire::Response(_) => 92, Wire::CookieReply(_) => 64, Wire::Data(m) => m.packet.len() + 16 }),
        octets_out(v) == (if v.len() == 0 { 0 } else { octets_out(v.drop_last()) + match v.last() { Msg::Net(w) => wire_len(w), _ => 0 } }),
        octets_got(v) == (if v.len() == 0 { 0 } else { octets_got(v.drop_last()) + match v.last() { Msg::Tun(p) => p.len(), _ => 0 } }),
        octets_shaken(es) == (if es.len() == 0 { 0 } else { octets_shaken(es.drop_last()) + shaken(es.last()) }),
        shaken(e) == (if e is Respond { 148nat } else if e is Complete { 92 } else { 0 }),
{
}

pub proof fn attempt_review<R: Rng>(x: HandshakeState<R>, k: u32, t: Tunn<R>, index: u32, at: usize, current: usize)
    ensures
        attempt_at(x, k) == (x is InitSent && x->InitSent_0.local_index.value == k),
        attempt_sent(t, index) == ({
            if t.handshake.state is InitSent && t.handshake.state->InitSent_0.local_index.value == index { t.handshake.state->InitSent_0.time_sent.t as int }
            else { t.handshake.previous->InitSent_0.time_sent.t as int }
        }),
        further(at, current) == ((at + if at as int % 8 == current as int % 8 { 2int } else { 1 }) % (usize::MAX + 1)),
{
}

pub proof fn retention<R: Rng>(t: Tunn<R>, x: HandshakeInitSentState<R>)
    ensures
        attempt_kept(t, x) == ({
            &&& t.s().pending[x.local_index.value] == Pending { secret: x.ephemeral_private.0@, at: Transcript { hash: x.hash@, chain: x.chaining_key@ } }
            &&& x.local_index.table.id() == t.handshake.index_table.id()
        }),
{
}

pub proof fn session_review<R: Rng>(t: Tunn<R>, x: Session<R>, since: u128, w: ReceivingKeyCounterValidator, y: model::Session, c: int)
    ensures
        session_kept(t, x, since) == ({
            let y = t.s().sessions[x.receiving_index.value];
            &&& t.s().sessions.contains_key(x.receiving_index.value) && x.receiving_index.table.id() == t.handshake.index_table.id()
            &&& y.peer == x.sending_index && y.recv == x.receiver@ && y.send == x.sender@ && y.sent == x.sending_key_counter && y.since == since
        }),
        window_kept(w, y, c) == ({
            &&& y.next == w.next && y.got.len() == w.receive_cnt
            &&& c >= y.next - 8192 && (c < y.next || c < 8192) ==> ((w.bitmap@[(c % 8192) / 64] >> ((c % 64) as u64)) & 1 == 1) == y.got.contains(c as nat)
        }),
{
}

pub proof fn timer_review(es: Seq<Event>, x: u128, d: u128, r: RangeInclusive)
    ensures
        was_shown(es, x) == (x == 0 || exists|n: int| 0 < n <= es.len() && (#[trigger] run(initial(), es.take(n))).clock == x),
        within(d, r) == (r.start <= d <= r.end || r.end <= d <= r.start),
{
}

pub proof fn caller_settings(seconds: Option<u16>, n: nat)
    ensures
        nanoseconds(seconds) == (if seconds is Some && seconds->0 > 0 { Some((seconds->0 * 1_000_000_000) as u128) } else { None }),
        usual_params() == ({
            TimerParams {
                keepalive_timeout: RangeInclusive { start: 10_000_000_000, end: 10_000_000_000 },
                new_handshake_timeout: RangeInclusive { start: 15_000_000_000, end: 15_333_000_000 },
                rekey_timeout: RangeInclusive { start: 5_000_000_000, end: 5_333_000_000 },
                rekey_after_time: RangeInclusive { start: 120_000_000_000, end: 120_000_000_000 },
            }
        }),
        up_to_16(n) == ((n + 15) / 16 * 16),
{
}

pub proof fn caller_clock<H: Host>(a: H, b: H)
    ensures
        one_look(a, b) == (a.clock() <= b.clock() && b.looks() <= a.looks() + 1 && b.drawn() == a.drawn() && b.dates() == a.dates()),
{
}

pub proof fn caller_state<R: Rng>(a: Tunn<R>, b: Tunn<R>)
    ensures
        as_chosen(a, b) == ({
            &&& b.timers.persistent_keepalive == a.timers.persistent_keepalive && b.timers.params == a.timers.params
            &&& b.handshake.params.preshared_key == a.handshake.params.preshared_key
        }),
        none_made(a, b) == (b.session_counter == a.session_counter && b.handshake.last_rtt == a.handshake.last_rtt),
{
}

} // verus!
