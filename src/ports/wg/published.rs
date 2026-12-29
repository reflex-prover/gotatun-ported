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
//! Caller-facing restatement and consequences of the claim. The unconditional
//! body equations are in definitions.rs and, for private fields, lock.rs.
use std::collections::HashSet;
use std::collections::VecDeque;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::resource::map::GhostMapAuth;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::rwlock::RwLockPredicate;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_handle::{GHist, GLog};
use crate::protocol::ghost_log_io::{recvd_gains, sent_gains, IoRec};
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::messages::*;
use crate::protocol::WireGuard::safety::*;
use crate::protocol::WireGuard::state::*;
use super::contracts::{attempt_sent, AsHost, AsRng, Dice, Outside};
use super::errors::{why, WireGuardError};
use super::exec_bridge::*;
use super::handshake::*;
use super::host::{horizon, Host, Rng};
use super::index_table::{was_taken, Index, IndexTable, Page, Receipt, Table, Tokens};
use super::journal::*;
use super::lock::{Mutex, Turn};
use super::notes::*;
use super::packet::*;
use super::psk::PresharedKey;
use super::run::*;
use super::ring;
use super::session::{bit, ReceivingKeyCounterValidator, Session};
use super::time::{Duration, Instant, RangeInclusive};
use super::timers::{TimerParams, Timers};
use super::tunn::*;
use super::x25519::{PublicKey, SharedSecret, StaticSecret};

verus! {

/// The messages and keys as the claim sees them, in full.
pub proof fn views_fixed(a: WgHandshakeInit, b: WgHandshakeResp, c: WgCookieReply, d: WgData, p: Packet, s: StaticSecret, q: PublicKey, k: PresharedKey)
    ensures
        WgKind::HandshakeInit(a)@ == Wire::Initiation(Initiation {
            sender: a.sender_idx, ephemeral: a.unencrypted_ephemeral@, statik: a.encrypted_static@, stamp: a.timestamp@, mac1: a.mac1@, mac2: a.mac2@ }),
        WgKind::HandshakeResp(b)@ == Wire::Response(Response {
            sender: b.sender_idx, receiver: b.receiver_idx, ephemeral: b.unencrypted_ephemeral@, empty: b.encrypted_nothing@, mac1: b.mac1@, mac2: b.mac2@ }),
        WgKind::CookieReply(c)@ == Wire::CookieReply(CookieReply { receiver: c.receiver_idx, nonce: c.nonce@, cookie: c.encrypted_cookie@ }),
        WgKind::Data(d)@ == Wire::Data(Data { receiver: d.header.receiver_idx, counter: d.header.counter, packet: d.encrypted_encapsulated_packet_and_tag@ }),
        p@ == p.buf@, s@ == s.0@, q@ == q.0@, k@ == k.0@,
{
}

/// A message has no field that its octets leave out, and a key is its octets.
pub proof fn fields_fixed()
    ensures
        forall|a: WgHandshakeInit, b: WgHandshakeInit| #![trigger a@, b@] a.sender_idx == b.sender_idx && a.unencrypted_ephemeral == b.unencrypted_ephemeral
            && a.encrypted_static == b.encrypted_static && a.timestamp == b.timestamp && a.mac1 == b.mac1 && a.mac2 == b.mac2 ==> a == b,
        forall|a: WgHandshakeResp, b: WgHandshakeResp| #![trigger a@, b@] a.sender_idx == b.sender_idx && a.receiver_idx == b.receiver_idx
            && a.unencrypted_ephemeral == b.unencrypted_ephemeral && a.encrypted_nothing == b.encrypted_nothing && a.mac1 == b.mac1 && a.mac2 == b.mac2 ==> a == b,
        forall|a: WgCookieReply, b: WgCookieReply| #![trigger a@, b@] a.receiver_idx == b.receiver_idx && a.nonce == b.nonce && a.encrypted_cookie == b.encrypted_cookie ==> a == b,
        forall|a: WgData, b: WgData| #![trigger a@, b@] a.header.receiver_idx == b.header.receiver_idx && a.header.counter == b.header.counter
            && a.encrypted_encapsulated_packet_and_tag == b.encrypted_encapsulated_packet_and_tag ==> a == b,
        forall|a: Packet, b: Packet| #![trigger a@, b@] a.buf == b.buf ==> a == b,
        forall|a: StaticSecret, b: StaticSecret| #![trigger a@, b@] a.0 == b.0 ==> a == b,
        forall|a: PublicKey, b: PublicKey| #![trigger a@, b@] a.0 == b.0 ==> a == b,
        forall|a: PresharedKey, b: PresharedKey| #![trigger a@, b@] a.0 == b.0 ==> a == b,
{
}

/// A tunnel has no place beside these fields where it could keep a thing: a message to send later, a key, or a second log. What each of them is
/// for is in `docs/ghost-log/wg/coupling.md`; those that no claim speaks of are named in `spec.md`.
pub proof fn tunnel_fields_fixed<R: Rng>()
    ensures
        forall|a: Tunn<R>, b: Tunn<R>| #![trigger a.journal, b.journal] a.handshake == b.handshake && a.sessions == b.sessions && a.current == b.current
            && a.session_counter == b.session_counter && a.packet_queue == b.packet_queue && a.timers == b.timers && a.tx_bytes == b.tx_bytes
            && a.rx_bytes == b.rx_bytes && a.jitter_rng == b.jitter_rng && a.journal == b.journal && a.turn == b.turn ==> a == b,
        forall|a: Handshake<R>, b: Handshake<R>| #![trigger a.params, b.params] a.params == b.params && a.index_table == b.index_table && a.previous == b.previous
            && a.state == b.state && a.cookies == b.cookies && a.last_handshake_timestamp == b.last_handshake_timestamp && a.stamper == b.stamper
            && a.last_rtt == b.last_rtt ==> a == b,
        forall|a: HandshakeInitSentState<R>, b: HandshakeInitSentState<R>| #![trigger a.local_index, b.local_index] a.local_index == b.local_index && a.hash == b.hash
            && a.chaining_key == b.chaining_key && a.ephemeral_private == b.ephemeral_private && a.time_sent == b.time_sent ==> a == b,
        forall|a: HandshakeState<R>| #![trigger a is Expired] a is None || a is InitSent || a is InitReceived || a is Expired,
        forall|a: HandshakeState<R>, b: HandshakeState<R>| #![trigger a is InitReceived, b is InitReceived] a is InitReceived && b is InitReceived
            && a->InitReceived_hash == b->InitReceived_hash && a->InitReceived_chaining_key == b->InitReceived_chaining_key
            && a->peer_ephemeral_public == b->peer_ephemeral_public && a->InitReceived_peer_index == b->InitReceived_peer_index ==> a == b,
        forall|a: Session<R>, b: Session<R>| #![trigger a.receiving_index, b.receiving_index] a.receiving_index == b.receiving_index
            && a.sending_index == b.sending_index && a.receiver == b.receiver && a.sender == b.sender && a.sending_key_counter == b.sending_key_counter
            && a.receiving_key_counter == b.receiving_key_counter ==> a == b,
        forall|a: Index<R>, b: Index<R>| #![trigger a.value, b.value] a.value == b.value && a.table == b.table && a.token == b.token ==> a == b,
        forall|a: IndexTable<R>, b: IndexTable<R>| #![trigger a.0, b.0] a.0 == b.0 ==> a == b,
        forall|a: Table<R>, b: Table<R>| #![trigger a.rng, b.rng] a.rng == b.rng && a.used == b.used && a.tokens == b.tokens
            && a.book == b.book && a.observed == b.observed ==> a == b,
{
}

pub proof fn parts_fixed()
    ensures
        forall|a: NoiseParams, b: NoiseParams| #![trigger a.static_public, b.static_public] a.static_public == b.static_public && a.static_private == b.static_private
            && a.peer_static_public == b.peer_static_public && a.static_shared == b.static_shared && a.sending_mac1_key == b.sending_mac1_key
            && a.preshared_key == b.preshared_key ==> a == b,
        forall|a: Cookies, b: Cookies| #![trigger a.index, b.index] a.last_mac1 == b.last_mac1 && a.index == b.index && a.write_cookie == b.write_cookie ==> a == b,
        forall|a: ReceivingKeyCounterValidator, b: ReceivingKeyCounterValidator| #![trigger a.next, b.next] a.next == b.next && a.receive_cnt == b.receive_cnt
            && a.bitmap == b.bitmap ==> a == b,
        forall|a: Timers, b: Timers| #![trigger a.timers, b.timers] a.is_initiator == b.is_initiator && a.time_started == b.time_started && a.timers == b.timers
            && a.session_timers == b.session_timers && a.want_keepalive == b.want_keepalive && a.want_handshake == b.want_handshake
            && a.persistent_keepalive == b.persistent_keepalive && a.persistent_keepalive_due == b.persistent_keepalive_due && a.params == b.params
            && a.keepalive_timeout == b.keepalive_timeout && a.new_handshake_timeout == b.new_handshake_timeout && a.rekey_timeout == b.rekey_timeout
            && a.rekey_after_time == b.rekey_after_time ==> a == b,
        forall|a: TimerParams, b: TimerParams| #![trigger a.keepalive_timeout, b.keepalive_timeout] a.keepalive_timeout == b.keepalive_timeout
            && a.new_handshake_timeout == b.new_handshake_timeout && a.rekey_timeout == b.rekey_timeout && a.rekey_after_time == b.rekey_after_time ==> a == b,
        forall|a: RangeInclusive, b: RangeInclusive| #![trigger a.start, b.start] a.start == b.start && a.end == b.end ==> a == b,
        forall|a: Tai64N, b: Tai64N| #![trigger a.secs, b.secs] a.secs == b.secs && a.nano == b.nano ==> a == b,
        forall|a: TimeStamper, b: TimeStamper| #![trigger a.duration_at_start, b.duration_at_start] a.duration_at_start == b.duration_at_start
            && a.instant_at_start == b.instant_at_start ==> a == b,
        forall|a: Instant, b: Instant| #![trigger a.t, b.t] a.t == b.t ==> a == b,
        forall|a: SharedSecret, b: SharedSecret| #![trigger a.0, b.0] a.0 == b.0 ==> a == b,
        forall|a: Journal, b: Journal| #![trigger a.log, b.log] a.log == b.log && a.received == b.received && a.sent == b.sent && a.input == b.input
            && a.output == b.output && a.page == b.page ==> a == b,
{
}

/// And each of these fields is of the type that is said here, so none can be made wider and hold something beside what it is for: the generator of
/// the jitter, for example, is the caller's own `R`.
pub proof fn tunnel_types_fixed<R: Rng>(t: Tunn<R>, h: Handshake<R>, a: HandshakeInitSentState<R>, s: Session<R>, i: Index<R>, n: IndexTable<R>, u: Table<R>)
{
    let _handshake: Handshake<R> = t.handshake;
    let _sessions: [Option<Session<R>>; 8] = t.sessions;
    let _slots: (usize, usize) = (t.current, t.session_counter);
    let _queue: VecDeque<Packet> = t.packet_queue;
    let _timers: Timers = t.timers;
    let _octets: (usize, usize) = (t.tx_bytes, t.rx_bytes);
    let _jitter: R = t.jitter_rng;
    let _ghost: (Journal, Tracked<Turn>) = (t.journal, t.turn);
    let _party: (NoiseParams, IndexTable<R>, Cookies) = (h.params, h.index_table, h.cookies);
    let _attempts: (HandshakeState<R>, HandshakeState<R>) = (h.state, h.previous);
    let _times: (Tai64N, TimeStamper, Option<u32>) = (h.last_handshake_timestamp, h.stamper, h.last_rtt);
    let _attempt: HandshakeState<R> = HandshakeState::InitSent(a);
    let _sent: (Index<R>, [u8; 32], [u8; 32], StaticSecret, Instant) = (a.local_index, a.hash, a.chaining_key, a.ephemeral_private, a.time_sent);
    let _session: (Index<R>, u32, [u8; 32], [u8; 32]) = (s.receiving_index, s.sending_index, s.receiver, s.sender);
    let _counters: (u64, ReceivingKeyCounterValidator) = (s.sending_key_counter, s.receiving_key_counter);
    let _index: (u32, IndexTable<R>, Tracked<GhostSingleton<u32>>) = (i.value, i.table, i.token);
    let _table: Arc<Mutex<Table<R>, Tokens>> = n.0;
    let _observed: Tracked<GhostVarAuth<Seq<u32>>> = u.observed;
    let _used: (R, HashSet<u32>, Tracked<GhostSetAuth<u32>>, Tracked<GhostMapAuth<int, Seq<(nat, u32)>>>) = (u.rng, u.used, u.tokens, u.book);
}

pub proof fn part_types_fixed(n: NoiseParams, c: Cookies, w: ReceivingKeyCounterValidator, t: Timers, p: TimerParams, r: RangeInclusive, s: Tai64N, x: TimeStamper, i: Instant, j: Journal)
{
    let _keys: (PublicKey, StaticSecret, PublicKey, SharedSecret) = (n.static_public, n.static_private, n.peer_static_public, n.static_shared);
    let _shared: ([u8; 32], Option<PresharedKey>) = (n.sending_mac1_key, n.preshared_key);
    let _cookies: (Option<[u8; 16]>, u32, Option<[u8; 16]>) = (c.last_mac1, c.index, c.write_cookie);
    let _window: (u64, u64, [u64; 128]) = (w.next, w.receive_cnt, w.bitmap);
    let _clock: (bool, Instant, [Duration; 9], [Duration; 8]) = (t.is_initiator, t.time_started, t.timers, t.session_timers);
    let _wanted: (Option<Duration>, Option<Duration>, Option<Duration>, bool) = (t.want_keepalive, t.want_handshake, t.persistent_keepalive, t.persistent_keepalive_due);
    let _due: (TimerParams, Duration, Duration, Duration, Duration) = (t.params, t.keepalive_timeout, t.new_handshake_timeout, t.rekey_timeout, t.rekey_after_time);
    let _ranges: (RangeInclusive, RangeInclusive, RangeInclusive, RangeInclusive) = (p.keepalive_timeout, p.new_handshake_timeout, p.rekey_timeout, p.rekey_after_time);
    let _ends: (u128, u128) = (r.start, r.end);
    let _stamp: (u64, u32, Duration, Instant, u128) = (s.secs, s.nano, x.duration_at_start, x.instant_at_start, i.t);
    let _log: (Tracked<GLog<T>>, Tracked<GHist<Seq<Input>>>, Tracked<GHist<Msg>>) = (j.log, j.received, j.sent);
    let _records: (Tracked<IoRec<Seq<Input>>>, Tracked<IoRec<Msg>>, Tracked<Page>) = (j.input, j.output, j.page);
}

/// There are no more kinds of anything than these.
pub proof fn kinds_fixed(m: WgKind, r: TunnResult, g: Got, e: WireGuardError, h: HalfHandshake, i: HalfHandshake)
    ensures
        m is HandshakeInit || m is HandshakeResp || m is CookieReply || m is Data,
        r is Done || r is Err || r is WriteToNetwork || r is WriteToTunnel,
        g is Handled || g is Sent || g is Unsent || g is Ran || g is Nothing,
        why(e) is Some || e is DestinationBufferTooSmall || e is IncorrectPacketLength || e is WrongPacketType || e is InvalidTai64nTimestamp || e is InvalidMac || e is LockFailed,
        h.peer_index == i.peer_index && h.peer_static_public == i.peer_static_public ==> h == i,
{
}

/// Each reason has an error of its own.
pub proof fn errors_fixed()
    ensures
        why(WireGuardError::InvalidAeadTag) == Some(Why::Forged), why(WireGuardError::WrongKey) == Some(Why::WrongKey),
        why(WireGuardError::WrongTai64nTimestamp) == Some(Why::Replayed), why(WireGuardError::UnexpectedPacket) == Some(Why::Unexpected),
        why(WireGuardError::WrongIndex) == Some(Why::WrongIndex), why(WireGuardError::InvalidPacket) == Some(Why::Malformed),
        why(WireGuardError::NoCurrentSession) == Some(Why::NoSession), why(WireGuardError::ConnectionExpired) == Some(Why::Spent),
        why(WireGuardError::InvalidCounter) == Some(Why::TooOld), why(WireGuardError::DuplicateCounter) == Some(Why::Repeated),
        // no other error stands for a reason, and no two for the same
        forall|e: WireGuardError| why(e) is None <==> e is DestinationBufferTooSmall || e is IncorrectPacketLength || e is WrongPacketType
            || e is InvalidTai64nTimestamp || e is InvalidMac || e is LockFailed,
        forall|e: WireGuardError, f: WireGuardError| why(e) is Some && why(e) == why(f) ==> e == f,
{
}

/// What the caller gets, as the log has it.
pub proof fn given_fixed(e: WireGuardError, m: WgKind, p: Packet, s: State, a: Event, r: Option<WgKind>)
    ensures
        given(TunnResult::Done) == Seq::<Msg>::empty(), given(TunnResult::WriteToNetwork(m)) == seq![Msg::Net(m@)], given(TunnResult::WriteToTunnel(p)) == seq![Msg::Tun(p@)],
        why(e) matches Some(y) ==> given(TunnResult::Err(e)) == seq![Msg::Refused(y)],
        why(e) is None ==> given(TunnResult::Err(e)) == Seq::<Msg>::empty(),
        sends(s, a, r) == (r is Some && outputs(s, a).len() == 1 && outputs(s, a)[0] == Msg::Net(r->Some_0@)),
{
    assert(r is Some ==> (outputs(s, a) =~= seq![Msg::Net(r->Some_0@)] <==> outputs(s, a).len() == 1 && outputs(s, a)[0] == Msg::Net(r->Some_0@)));
}

/// Several actions in a row.
pub proof fn rows_fixed(s: State, es: Seq<Event>, e: Event)
    ensures
        run(s, seq![]) == s, legal(s, seq![]), outs(s, seq![]) == Seq::<Msg>::empty(), secrets(seq![]) == Seq::<Bytes>::empty(), ins(seq![]) == Seq::<Seq<Input>>::empty(),
        run(s, es.push(e)) == advance(run(s, es), e), legal(s, es.push(e)) == (legal(s, es) && can(run(s, es), e)),
        outs(s, es.push(e)) == outs(s, es) + outputs(run(s, es), e), ins(es.push(e)) == ins(es).push(inputs(e)),
        secrets(es.push(e)) == match e {
            Event::Initiate { index, secret, reading, lost } => secrets(es).push(secret),
            Event::Respond { m, index, secret, lost, gone } => secrets(es).push(secret),
            _ => secrets(es),
        },
{
    hide(advance);
    hide(can);
    hide(outputs);
    hide(inputs);
    assert(es.push(e).drop_last() =~= es);
    assert(ins(seq![]) =~= Seq::<Seq<Input>>::empty());
    assert(ins(es.push(e)) =~= ins(es).push(inputs(e)));
}

/// Exact ephemeral sequence and wall history. Steady readings are bounded by the call interval and the count by twice the action count.
pub proof fn fed_fixed<H: Host>(es: Seq<Event>, a: H, b: H)
    ensures
        fed(es, a, b) == ({
            &&& a.clock() <= b.clock() && b.drawn() == a.drawn() + secrets(es) && b.dates() == a.dates() && b.looks() <= a.looks() + es.len() + es.len()
            &&& forall|k: int| 0 <= k < es.len() ==> (reading_of(#[trigger] es[k]) is Some ==> a.clock() <= reading_of(es[k])->0 <= b.clock())
            &&& forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k] is Initiate ==> es[k]->Initiate_reading < 0x2000_0000_0000_0000 * 1_000_000_000)
        }),
        horizon() == 0x2000_0000_0000_0000 * 1_000_000_000,
{
}

/// What an attempt at a handshake and at sending mean.
pub proof fn sending_fixed(s: State, es: Seq<Event>, r: Option<WgKind>, from: From)
    ensures
        initiates(s, es, r) == if s.gave_up {
            es.len() == 2 && es[0] is Restart && es[1] is Initiate && sends(advance(s, es[0]), es[1], r)
        } else { es.len() == 1 && es[0] is Initiate && sends(s, es[0], r) },
        s.trying is Some ==> asks(s, es, r) == (es.len() == 0 && r is None), s.trying is None ==> asks(s, es, r) == initiates(s, es, r),
        can_send(s) ==> sent_or_waits(s, from, es, r) == (es.len() == 1 && es[0] == (Event::Send { from }) && sends(s, es[0], r)),
        !can_send(s) ==> sent_or_waits(s, from, es, r) == (es.len() > 0 && es[0] == (Event::Wait { from }) && asks(advance(s, es[0]), es.skip(1), r)),
{
    hide(advance);
    hide(sends);
    hide(can_send);
    reveal_with_fuel(run, 2);
    if es.len() > 0 {
        assert(es.take(0) =~= seq![]);
        assert(es.take(1).drop_last() =~= seq![]);
        assert(es.take(1).last() == es[0]);
    }
    assert(es.len() == 1 && es[0] == (Event::Send { from }) ==> es =~= seq![Event::Send { from }]);
}

pub proof fn timers_fixed(s: State, es: Seq<Event>, r: Result<Option<WgKind>, WireGuardError>)
    ensures
        timers_ran(s, es, r) ==> es.len() > 0 && es[0] is Clock,
        es.len() > 0 && es[0] is Clock && advance(s, es[0]).gave_up ==> timers_ran(s, es, r) == ({
            &&& r is Err && r->Err_0 is ConnectionExpired
            &&& if s.gave_up { es.len() == 1 } else { es.len() == 2 && es[1] is Restart }
        }),
        es.len() > 0 && es[0] is Clock && !advance(s, es[0]).gave_up ==> timers_ran(s, es, r) == (r is Ok && ({
            ||| es.len() == 1 && r->Ok_0 is None
            ||| initiates(advance(s, es[0]), es.skip(1), r->Ok_0)
            ||| sent_or_waits(advance(s, es[0]), From::Timer, es.skip(1), r->Ok_0)
        })),
{
    hide(advance);
    hide(initiates);
    hide(sent_or_waits);
}

/// A message is refused exactly when the model objects, with the model's reason; if not, the action that takes it is recorded.
pub proof fn taking_fixed(s: State, w: Wire, es: Seq<Event>, r: TunnResult)
    ensures
        took(s, w, es, r) == ({
            &&& es.len() == 1 && given(r) == outputs(s, es[0]) && (r is Err) == (objection(s, w) is Some)
            &&& match es[0] {
                Event::Refuse { m } => objection(s, w) is Some && m == w,
                Event::Respond { m, index, secret, lost, gone } => objection(s, w) is None && w == Wire::Initiation(m),
                Event::Complete { m, gone } => objection(s, w) is None && w == Wire::Response(m),
                Event::Cookie { m } => objection(s, w) is None && w == Wire::CookieReply(m),
                Event::Deliver { m } => objection(s, w) is None && w == Wire::Data(m),
                _ => false,
            }
        }),
{
    hide(objection);
    hide(outputs);
}

/// What each call does.
pub proof fn answers_fixed(s: State, op: Op, es: Seq<Event>, got: Got)
    ensures
        answers(s, op, es, got) == match (op, got) {
            (Op::Incoming(m), Got::Handled(r)) => took(s, m@, es, r),
            (Op::Outgoing { packet, mtu }, Got::Sent(r)) => sent_or_waits(s, From::Caller { packet: packet@, mtu: mtu as nat }, es, r),
            (Op::Raw(p), Got::Sent(r)) => can_send(s) && es == seq![Event::Send { from: From::Raw { packet: p@ } }] && sends(s, es[0], r),
            (Op::Raw(p), Got::Unsent(q)) => !can_send(s) && es.len() == 0 && p == q,
            (Op::Queued { mtu }, Got::Sent(r)) => if s.waiting.len() == 0 { es.len() == 0 && r is None } else { sent_or_waits(s, From::Queue { mtu: mtu as nat }, es, r) },
            (Op::Timers, Got::Ran(r)) => timers_ran(s, es, r),
            (Op::Initiate { force }, Got::Sent(r)) => if !force && s.trying is Some { es.len() == 0 && r is None } else { initiates(s, es, r) },
            (Op::Reset, Got::Nothing) => es.len() == 1 && es[0] is Reset,
            (Op::SetKey(k), Got::Nothing) => es == seq![Event::SetKey { secret: k@, public: public_of(k@) }],
            (Op::SetPsk(k), Got::Nothing) => es == seq![Event::SetPsk { psk: match k { Some(k) => k@, None => zeros(32) } }],
            (Op::SetKeepalive(_), Got::Nothing) => es.len() == 0,
            (Op::SetParams(_), Got::Nothing) => es.len() == 0,
            _ => false,
        },
        ip_sized(op) == (op is Outgoing ==> op->packet@.len() <= 65535),
{
    hide(took);
    hide(sent_or_waits);
    hide(timers_ran);
    hide(initiates);
    hide(can_send);
    hide(sends);
}

/// A tunnel starts with what its caller gave, and with the clocks' readings.
pub proof fn opening_fixed<R: Rng, H: Host>(v: Seq<Setup<R>>, n: int, t: Trace<H, R>, a: H, b: H, j: int)
    requires 0 <= j < n, opened_right(v, n, t, a, b),
    ensures
        t.opened[j] is Open, t.states[0][j] == advance(initial(), t.opened[j]),
        t.opened[j]->Open_id == (Identity {
            secret: v[j].secret.0@, public: public_of(v[j].secret.0@), peer: v[j].peer.0@, psk: if v[j].psk is Some { v[j].psk->Some_0.0@ } else { zeros(32) } }),
        a.clock() <= t.opened[j]->steady <= t.opened[j]->zero <= b.clock(), t.opened[j]->wall < horizon(),
        // the time of day is what the wall clock said while the tunnels were opened, one reading for each
        b.dates().len() == a.dates().len() + n, forall|i: int| 0 <= i < a.dates().len() ==> b.dates()[i] == a.dates()[i],
        t.opened[j]->wall == b.dates()[a.dates().len() + j],
        // The total number of steady reads equals twice the number of setups.
        b.looks() == a.looks() + n + n,
{
    hide(advance);
    assert(opens(v[j], t.opened[j], a, b));
    assert forall|i: int| 0 <= i < a.dates().len() implies b.dates()[i] == a.dates()[i] by { assert(b.dates().take(a.dates().len() as int)[i] == b.dates()[i]); }
}

/// Every call is judged, on its own tunnel, and the others stay as they are.
pub proof fn runs_fixed<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>)
    ensures
        run_right(ops, gots, t) == ({
            &&& gots.len() == ops.len() && t.did.len() == ops.len() && t.hosts.len() == ops.len() + 1 && t.states.len() == ops.len() + 1
            &&& forall|k: int| 0 <= k < ops.len() ==> #[trigger] call_right(ops, gots, t, k)
            &&& forall|k: int| 0 <= k <= ops.len() ==> all_apart(#[trigger] t.states[k])
        }),
{
}

pub proof fn calls_fixed<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, k: int, i: int)
    requires call_right(ops, gots, t, k), 0 <= k < ops.len(), 0 <= i < t.states[k].len(),
    ensures
        ({
            let (j, s) = (ops[k].0 as int, t.states[k][ops[k].0 as int]);
            &&& answers(s, ops[k].1, t.did[k], gots[k]) && legal(s, t.did[k]) && fed(t.did[k], t.hosts[k], t.hosts[k + 1])
            &&& t.states[k + 1].len() == t.states[k].len() && t.states[k + 1][i] == if i == j { run(s, t.did[k]) } else { t.states[k][i] }
        }),
{
    hide(answers);
    hide(legal);
    hide(run);
    hide(fed);
}

/// The same index names nothing in two tunnels, whether of a session or of a handshake under way.
pub proof fn apart_fixed(v: Seq<State>, i: int, j: int, k: u32)
    requires all_apart(v), 0 <= i < v.len(), 0 <= j < v.len(), i != j, v[i].sessions.contains_key(k) || v[i].pending.contains_key(k),
    ensures !v[j].sessions.contains_key(k), !v[j].pending.contains_key(k),
{
    assert(apart(v[i], v[j]));
    assert(uses(v[i], k));
}

/// The actions of one tunnel are those of its calls, in order.
pub proof fn theirs_fixed(ops: Seq<(usize, Op)>, did: Seq<Seq<Event>>, es: Seq<Event>, j: int)
    requires did.len() < ops.len(),
    ensures
        theirs(ops, seq![], j) == Seq::<Event>::empty(),
        theirs(ops, did.push(es), j) == if ops[did.len() as int].0 == j { theirs(ops, did, j) + es } else { theirs(ops, did, j) },
{
    assert(did.push(es).drop_last() =~= did);
}

/// The log is a record of what crossed the boundary.
pub proof fn logs_fixed(j: Journal, opened: Event, es: Seq<Event>)
    requires logged(j, opened, es),
    ensures
        j.input@@ == ins(seq![opened] + es), j.output@@ == outs(advance(initial(), opened), es),
        rx(j.log@@) == j.input@@, tx(j.log@@) == j.output@@, events(j.log@@) == seq![opened] + es,
        replay::<T>(j.log@@) == run(advance(initial(), opened), es), can(initial(), opened), legal(advance(initial(), opened), es),
        log_inv::<T>(j.log@@, ()), fully_closed::<T>(j.log@@), inv(replay::<T>(j.log@@)),
{
    hide(inv);
    hide(run);
    hide(legal);
    hide(outs);
    hide(advance);
    hide(can);
}

pub proof fn projections_fixed(l: Seq<Entry<T>>, x: Entry<T>)
    ensures
        rx(seq![]) == Seq::<Seq<Input>>::empty(), tx(seq![]) == Seq::<Msg>::empty(), events(seq![]) == Seq::<Event>::empty(),
        rx(l.push(x)) == match x { Entry::Recv(_, Msg::In(b)) => rx(l).push(b), _ => rx(l) },
        tx(l.push(x)) == match x { Entry::Send(_, m) => tx(l).push(m), _ => tx(l) },
        events(l.push(x)) == match x { Entry::Close(e) => events(l).push(e), _ => events(l) },
{
    assert(l.push(x).drop_last() =~= l);
}

/// What one call records.
pub proof fn did_fixed(a: Journal, b: Journal, es: Seq<Event>)
    requires b.did(a, es),
    ensures
        b.events() == a.events() + es, b.state() == run(a.state(), es), legal(a.state(), es),
        recvd_gains(a.received@@, b.received@@, ins(es)), sent_gains(a.sent@@, b.sent@@, outs(a.state(), es)),
{
}

/// Pin both directions, including the precondition a caller must establish.
pub proof fn boundaries_fixed<R: Rng, H: Host>(a: Tunn<R>, b: Tunn<R>, h0: H, h1: H, l: Seq<Entry<T>>)
    ensures
        b.ready(h1) == (b.ok() && b.s().seen <= h1.clock() && b.handshake.timely(h1.clock())),
        always_safe(l) == (forall|i: int| 0 <= i < trace_of::<T>(l).len() ==> holds(#[trigger] trace_of::<T>(l)[i])),
        b.ran(a, h0, h1) == (b.went(a, h0, h1) && b.settings() == a.settings()),
        b.went(a, h0, h1) == ({
            let es = b.journal.events().skip(a.journal.events().len() as int);
            &&& b.journal.did(a.journal, es) && fed(es, h0, h1)
            &&& b.handshake.index_table.id() == a.handshake.index_table.id()
            &&& b.handshake.tried(a.handshake, h1.clock(), es)
        }),
{
    hide(Tunn::ok);
    hide(holds);
    hide(Journal::did);
    hide(fed);
}

/// A new time requires this call's send and a fresh index. Every surviving
/// attempt keeps its send time, including when moved to the previous slot.
pub proof fn send_time_fixed<R: Rng, H: Host>(a: Tunn<R>, b: Tunn<R>, h0: H, h1: H, i: u32)
    requires a.ready(h0), b.ready(h1), b.went(a, h0, h1),
    ensures
        if b.done(a).len() > 0 && b.done(a).last() is Initiate {
            let k = b.done(a).last()->Initiate_index;
            &&& b.handshake.state is InitSent && b.handshake.state->InitSent_0.local_index.value == k
            &&& !a.s().pending.contains_key(k)
            &&& b.handshake.state->InitSent_0.time_sent.t == h1.clock()
            &&& b.handshake.previous == a.handshake.state
        } else {
            &&& b.handshake.state is InitSent ==> b.handshake.state == a.handshake.state
            &&& b.handshake.previous is InitSent ==> b.handshake.previous == a.handshake.previous || b.handshake.previous == a.handshake.state
        },
        a.s().pending.contains_key(i) && b.s().pending.contains_key(i) ==> attempt_sent(b, i) == attempt_sent(a, i),
{
    hide(fed);
    hide(Journal::did);
    attempts_fixed(a, h0);
    attempts_fixed(b, h1);
}

/// A timer call with just Clock cannot give up an active attempt. Giving
/// up would require a second action, Restart, in the same call.
pub proof fn clock_only_fixed<R: Rng, H: Host>(a: Tunn<R>, b: Tunn<R>, h0: H, h1: H, r: Result<Option<WgKind>, WireGuardError>)
    requires
        a.ready(h0), b.ready(h1), b.ran(a, h0, h1), timers_ran(a.s(), b.done(a), r),
        b.done(a).len() == 1, a.handshake.state is InitSent,
    ensures b.handshake.state == a.handshake.state,
{
    hide(fed);
    hide(legal);
    hide(outs);
    hide(initiates);
    hide(sent_or_waits);
    attempts_fixed(a, h0);
    attempts_fixed(b, h1);
    assert(!a.s().gave_up);
    assert(b.done(a).drop_last() =~= seq![]);
    reveal_with_fuel(run, 2);
    assert(b.s() == advance(a.s(), b.done(a)[0]));
    assert(!b.s().gave_up);
    assert(b.s().trying == a.s().trying);
}

/// What `ran` and `ready` say of a tunnel after a call.
pub proof fn ran_fixed<R: Rng, H: Host>(a: Tunn<R>, b: Tunn<R>, h0: H, h1: H)
    requires b.ran(a, h0, h1), b.ready(h1),
    ensures
        b.journal.did(a.journal, b.journal.events().skip(a.journal.events().len() as int)), fed(b.done(a), h0, h1), b.s() == run(a.s(), b.done(a)),
        b.done(a) == b.journal.events().skip(a.journal.events().len() as int), b.s() == replay::<T>(b.journal.log@@), b.s().seen <= h1.clock(),
        b.handshake.index_table.id() == a.handshake.index_table.id(), b.journal.inv(), inv(b.s()),
        // what the caller chose stays, and nobody waits for the lock of the table after the call
        b.timers.persistent_keepalive == a.timers.persistent_keepalive, b.timers.params == a.timers.params,
        b.handshake.params.preshared_key == a.handshake.params.preshared_key, !b.turn@.holds(),
        // the numbers that the tunnel took from the table are its actions' indices, all of them, in order
        b.journal.page@.id() == b.handshake.index_table.id().book, b.journal.page@.value().len() == indexes(b.journal.events()).len(),
        forall|i: int| 0 <= i < b.journal.page@.value().len() ==> (#[trigger] b.journal.page@.value()[i]).1 == indexes(b.journal.events())[i],
        // a tunnel's own fields say the same as its log (and below)
        b.s().waiting.len() == b.packet_queue@.len(),
        forall|i: int| 0 <= i < b.packet_queue@.len() ==> b.s().waiting[i] == (#[trigger] b.packet_queue@[i])@,
        // The last reading may replace a time only for a fresh initiation.
        b.handshake.state is InitSent ==> b.handshake.state == a.handshake.state || (
            b.done(a).len() > 0 && b.done(a).last() is Initiate && b.done(a).last()->Initiate_index == b.handshake.state->InitSent_0.local_index.value
            && b.handshake.state->InitSent_0.time_sent.t == h1.clock()),
        b.handshake.previous is InitSent ==> b.handshake.previous == a.handshake.previous || b.handshake.previous == a.handshake.state,
{
    hide(inv);
    hide(run);
    hide(legal);
    hide(outs);
    hide(fed);
}

// ---- what a tunnel's own fields hold between two calls: what the log says, field by field. `spec.md` names what is left open ----

/// The keys and what follows from them, the clocks' first readings, the greatest timestamp, and the cookie.
pub proof fn party_fixed<R: Rng, H: Host>(t: Tunn<R>, h: H)
    requires t.ready(h),
    ensures
        t.s().open,
        t.s().id.secret == t.handshake.params.static_private.0@, t.s().id.public == t.handshake.params.static_public.0@,
        t.s().id.peer == t.handshake.params.peer_static_public.0@,
        t.s().id.psk == if t.handshake.params.preshared_key is Some { t.handshake.params.preshared_key->Some_0.0@ } else { zeros(32) },
        t.handshake.params.static_public.0@ == public_of(t.handshake.params.static_private.0@),
        t.handshake.params.static_shared.0@ == dh(t.handshake.params.static_private.0@, t.handshake.params.peer_static_public.0@),
        t.handshake.params.sending_mac1_key@ == hash(label_mac1() + t.handshake.params.peer_static_public.0@),
        t.s().wall == t.handshake.stamper.duration_at_start, t.s().steady == t.handshake.stamper.instant_at_start.t,
        t.s().latest == t.handshake.last_handshake_timestamp.secs * 0x1_0000_0000 + t.handshake.last_handshake_timestamp.nano,
        t.s().cookie == if t.handshake.cookies.write_cookie is Some { Some(t.handshake.cookies.write_cookie->Some_0@) } else { None },
        t.s().asked == if t.handshake.cookies.last_mac1 is Some { Some((t.handshake.cookies.index, t.handshake.cookies.last_mac1->Some_0@)) } else { None },
        t.handshake.cookies.last_mac1 is None ==> t.handshake.cookies.index == 0,
{
}

/// The attempts at a handshake. There is none of the peer's between two calls: it is answered in the call that takes it.
pub proof fn attempts_fixed<R: Rng, H: Host>(t: Tunn<R>, h: H)
    requires t.ready(h),
    ensures
        !(t.handshake.state is InitReceived), !(t.handshake.previous is InitReceived), t.s().gave_up == (t.handshake.state is Expired),
        t.s().trying == if t.handshake.state is InitSent { Some(t.handshake.state->InitSent_0.local_index.value) } else { None },
        forall|k: u32| #[trigger] t.s().pending.contains_key(k) <==> attempt_at(t.handshake.state, k) || attempt_at(t.handshake.previous, k),
        forall|k: u32| !(#[trigger] attempt_at(t.handshake.state, k) && attempt_at(t.handshake.previous, k)),
        t.handshake.state is InitSent ==> attempt_kept(t, t.handshake.state->InitSent_0),
        t.handshake.previous is InitSent ==> attempt_kept(t, t.handshake.previous->InitSent_0),
        // each was sent after the tunnel was made and not later than now, and the last answer took no longer than that
        t.handshake.state is InitSent ==> t.s().steady <= t.handshake.state->InitSent_0.time_sent.t <= h.clock(),
        t.handshake.previous is InitSent ==> t.s().steady <= t.handshake.previous->InitSent_0.time_sent.t <= h.clock(),
        t.handshake.last_rtt is Some ==> t.s().steady + t.handshake.last_rtt->0 * 1_000_000 <= h.clock(),
{
}

pub open spec fn attempt_at<R: Rng>(x: HandshakeState<R>, k: u32) -> bool { x is InitSent && x->InitSent_0.local_index.value == k }

pub open spec fn attempt_kept<R: Rng>(t: Tunn<R>, x: HandshakeInitSentState<R>) -> bool {
    &&& t.s().pending[x.local_index.value] == Pending { secret: x.ephemeral_private.0@, at: Transcript { hash: x.hash@, chain: x.chaining_key@ } }
    &&& x.local_index.table.id() == t.handshake.index_table.id()
}

/// The sessions: what slot `i` has, and the bit for counter `c` in its window.
pub proof fn slots_fixed<R: Rng, H: Host>(t: Tunn<R>, h: H, i: int, c: int)
    requires t.ready(h), 0 <= i < 8, 0 <= c,
    ensures
        t.sessions@[i] is Some ==> session_kept(t, t.sessions@[i]->0, t.timers.session_timers@[i]),
        t.sessions@[i] is Some ==> window_kept(t.sessions@[i]->0.receiving_key_counter, t.s().sessions[t.sessions@[i]->0.receiving_index.value], c),
        forall|k: u32| #[trigger] t.s().sessions.contains_key(k) ==> exists|j: int| 0 <= j < 8 && (#[trigger] t.sessions@[j]) is Some && t.sessions@[j]->0.receiving_index.value == k,
        forall|j: int| 0 <= j < 8 && j != i && t.sessions@[i] is Some && (#[trigger] t.sessions@[j]) is Some ==> t.sessions@[i]->0.receiving_index.value != t.sessions@[j]->0.receiving_index.value,
        t.current < 8, t.s().current == if t.sessions@[t.current as int] is Some { Some(t.sessions@[t.current as int]->0.receiving_index.value) } else { None },
        // the search for a slot went one or two on for each session that was made, and no more
        t.session_counter <= t.s().made + t.s().made, t.s().made + t.s().made <= usize::MAX ==> t.s().made <= t.session_counter,
{
    if let Some(x) = t.sessions@[i] {
        assert(ring::is_one(x, t.timers.session_timers@[i] as nat, t.handshake.index_table.id(), t.s().sessions));
        assert(session_ok(t.s(), t.s().sessions[x.receiving_index.value]));
        assert(bit(x.receiving_key_counter.bitmap@, c) == ((x.receiving_key_counter.bitmap@[(c % 8192) / 64] >> ((c % 64) as u64)) & 1 == 1));
        let y = t.s().sessions[x.receiving_index.value];
        if c < y.next && y.next <= c + 8192 { assert(y.got.contains(c as nat) == bit(x.receiving_key_counter.bitmap@, c)); }
    }
    assert forall|k: u32| #[trigger] t.s().sessions.contains_key(k) implies exists|j: int| 0 <= j < 8 && (#[trigger] t.sessions@[j]) is Some && t.sessions@[j]->0.receiving_index.value == k by {
        assert(ring::present(t.sessions@, k));
        let j = choose|j: int| 0 <= j < 8 && ring::named(#[trigger] t.sessions@[j], k);
        assert(t.sessions@[j] is Some);
    }
    assert forall|j: int| 0 <= j < 8 && j != i && t.sessions@[i] is Some && (#[trigger] t.sessions@[j]) is Some implies
        t.sessions@[i]->0.receiving_index.value != t.sessions@[j]->0.receiving_index.value by {
        assert(!ring::named(t.sessions@[j], t.sessions@[i]->0.receiving_index.value));
    }
}

pub open spec fn session_kept<R: Rng>(t: Tunn<R>, x: Session<R>, since: u128) -> bool {
    let y = t.s().sessions[x.receiving_index.value];
    &&& t.s().sessions.contains_key(x.receiving_index.value) && x.receiving_index.table.id() == t.handshake.index_table.id()
    &&& y.peer == x.sending_index && y.recv == x.receiver@ && y.send == x.sender@ && y.sent == x.sending_key_counter && y.since == since
}

/// The bit is set exactly if the counter was taken. One that stands for no counter yet, or for one not yet seen, is 0.
pub open spec fn window_kept(w: ReceivingKeyCounterValidator, y: crate::protocol::WireGuard::state::Session, c: int) -> bool {
    &&& y.next == w.next && y.got.len() == w.receive_cnt
    &&& c >= y.next - 8192 && (c < y.next || c < 8192) ==> ((w.bitmap@[(c % 8192) / 64] >> ((c % 64) as u64)) & 1 == 1) == y.got.contains(c as nat)
}

/// The times: none is later than the tunnel's clock. And each deadline is one that the tuning allows.
pub proof fn times_fixed<R: Rng, H: Host>(t: Tunn<R>, h: H)
    requires t.ready(h),
    ensures
        t.s().zero == t.timers.time_started.t, t.s().clock == t.timers.timers@[0], t.s().established == t.timers.timers@[1], t.s().began == t.timers.timers@[2],
        t.s().cookie_at == t.timers.timers@[7],
        forall|i: int| 0 <= i < 9 ==> #[trigger] t.timers.timers@[i] <= t.timers.timers@[0],
        forall|i: int| 0 <= i < 8 ==> #[trigger] t.timers.session_timers@[i] <= t.timers.timers@[0],
        t.timers.want_keepalive is Some ==> t.timers.want_keepalive->0 <= t.timers.timers@[0],
        t.timers.want_handshake is Some ==> t.timers.want_handshake->0 <= t.timers.timers@[0],
        within(t.timers.keepalive_timeout, t.timers.params.keepalive_timeout), within(t.timers.new_handshake_timeout, t.timers.params.new_handshake_timeout),
        within(t.timers.rekey_timeout, t.timers.params.rekey_timeout), within(t.timers.rekey_after_time, t.timers.params.rekey_after_time),
        // and each is one that the tunnel's clock has shown
        forall|i: int| 0 <= i < 9 ==> was_shown(t.journal.events(), #[trigger] t.timers.timers@[i]),
        forall|i: int| 0 <= i < 8 ==> was_shown(t.journal.events(), #[trigger] t.timers.session_timers@[i]),
        t.timers.want_keepalive is Some ==> was_shown(t.journal.events(), t.timers.want_keepalive->0),
        t.timers.want_handshake is Some ==> was_shown(t.journal.events(), t.timers.want_handshake->0),
{
    reveal(times_of);
    let es = t.journal.events();
    assert forall|i: int| 0 <= i < 9 implies was_shown(es, #[trigger] t.timers.timers@[i]) by { shown_is(es, t.timers.timers@[i] as nat); }
    assert forall|i: int| 0 <= i < 8 implies was_shown(es, #[trigger] t.timers.session_timers@[i]) by { shown_is(es, t.timers.session_timers@[i] as nat); }
    if let Some(x) = t.timers.want_keepalive { shown_is(es, x as nat); }
    if let Some(x) = t.timers.want_handshake { shown_is(es, x as nat); }
}

/// The tunnel's clock said so after one of these actions, or it is the 0 with which it began.
pub open spec fn was_shown(es: Seq<Event>, x: u128) -> bool { x == 0 || exists|n: int| 0 < n <= es.len() && (#[trigger] run(initial(), es.take(n))).clock == x }

proof fn shown_is(es: Seq<Event>, x: nat)
    requires shown_times(es).contains(x),
    ensures x == 0 || exists|n: int| 0 < n <= es.len() && (#[trigger] run(initial(), es.take(n))).clock == x,
    decreases es.len(),
{
    hide(run);
    reveal_with_fuel(shown_times, 1);
    let n = es.len() as int;
    if n > 0 {
        assert(es.take(n) =~= es);
        if x != run(initial(), es.take(n)).clock {
            shown_is(es.drop_last(), x);
            if x != 0 {
                let k = choose|k: int| 0 < k <= n - 1 && (#[trigger] run(initial(), es.drop_last().take(k))).clock == x;
                assert(es.drop_last().take(k) =~= es.take(k));
            }
        }
    }
}

/// What the tunnel counts for its caller: the octets of the messages that went out, and those of the handshake messages that it took and of the packets
/// that the caller got. Both are of the log, and begin at 0 again after the greatest number.
pub proof fn counts_fixed<R: Rng, H: Host>(t: Tunn<R>, h: H)
    requires t.ready(h),
    ensures
        t.tx_bytes == octets_out(t.journal.sent@@) as int % (usize::MAX + 1),
        t.rx_bytes == (octets_shaken(t.journal.events()) + octets_got(t.journal.sent@@)) as int % (usize::MAX + 1),
{
    reveal(counted);
}

pub proof fn octets_fixed(v: Seq<Msg>, m: Msg, es: Seq<Event>, e: Event)
    ensures
        octets_out(seq![]) == 0, octets_got(seq![]) == 0, octets_shaken(seq![]) == 0,
        octets_out(v.push(m)) == octets_out(v) + match m {
            Msg::Net(Wire::Initiation(_)) => 148, Msg::Net(Wire::Response(_)) => 92, Msg::Net(Wire::CookieReply(_)) => 64, Msg::Net(Wire::Data(d)) => d.packet.len() + 16, _ => 0,
        },
        octets_got(v.push(m)) == octets_got(v) + match m { Msg::Tun(p) => p.len(), _ => 0 },
        octets_shaken(es.push(e)) == octets_shaken(es) + match e {
            Event::Respond { m, index, secret, lost, gone } => 148nat, Event::Complete { m, gone } => 92, _ => 0,
        },
{
    assert(v.push(m).drop_last() =~= v);
    assert(es.push(e).drop_last() =~= es);
}

/// Between the two ends, whichever is the greater.
pub open spec fn within(d: u128, r: RangeInclusive) -> bool { r.start <= d <= r.end || r.end <= d <= r.start }

/// The indices of a tunnel's actions, in order.
pub proof fn indexes_fixed(es: Seq<Event>, e: Event)
    ensures
        indexes(seq![]) == Seq::<u32>::empty(),
        indexes(es.push(e)) == match e {
            Event::Initiate { index, secret, reading, lost } => indexes(es).push(index),
            Event::Respond { m, index, secret, lost, gone } => indexes(es).push(index),
            _ => indexes(es),
        },
{
    indexes_push(es, e);
    assert(indexes(es) + index_of(e) =~= match e {
        Event::Initiate { index, secret, reading, lost } => indexes(es).push(index),
        Event::Respond { m, index, secret, lost, gone } => indexes(es).push(index),
        _ => indexes(es),
    });
}

/// Allocation positions in the generator history are distinct, even across tunnels.
/// They are ordered within each tunnel. Numeric values may recur.
/// This relation does not timestamp individual draws.
pub proof fn draws_fixed<R: Rng>(d: Draws<R>, before: Seq<u32>, all: Seq<Seq<Event>>, j: int, i: int, n: int)
    requires draws_right(d, before, all), 0 <= j < all.len(), 0 <= i < indexes(all[j]).len(),
    ensures
        before.len() <= d.places[j][i] < d.dice.rolled().len(), d.dice.rolled()[d.places[j][i] as int] == indexes(all[j])[i],
        forall|n: int| 0 <= n < before.len() ==> #[trigger] d.dice.rolled()[n] == before[n],
        forall|k: int, l: int| 0 <= k < all.len() && 0 <= l < indexes(all[k]).len() && (j != k || i != l) ==> d.places[j][i] != #[trigger] d.places[k][l],
        forall|l: int| 0 <= l < i ==> #[trigger] d.places[j][l] < d.places[j][i],
{
    assert(d.places[j].len() == indexes(all[j]).len());
    assert forall|n: int| 0 <= n < before.len() implies #[trigger] d.dice.rolled()[n] == before[n] by { assert(d.dice.rolled().take(before.len() as int)[n] == d.dice.rolled()[n]); }
    assert forall|k: int, l: int| 0 <= k < all.len() && 0 <= l < indexes(all[k]).len() && (j != k || i != l) implies d.places[j][i] != #[trigger] d.places[k][l] by {
        assert(d.places[k].len() == indexes(all[k]).len());
    }
}

pub proof fn passed_fixed<R: Rng>(d: Draws<R>, before: Seq<u32>, all: Seq<Seq<Event>>, n: int)
    requires draws_right(d, before, all), before.len() <= n < d.dice.rolled().len(),
    ensures
        exists|j: int, i: int| 0 <= j < all.len() && 0 <= i < indexes(all[j]).len() && #[trigger] d.places[j][i] <= n
            && d.dice.rolled()[d.places[j][i] as int] == d.dice.rolled()[n],
{
    assert(accounted(d.dice.rolled(), d.places, n));
    let (j, i) = choose|j: int, i: int| 0 <= j < d.places.len() && 0 <= i < d.places[j].len() && #[trigger] d.places[j][i] <= n
        && d.dice.rolled()[d.places[j][i] as int] == d.dice.rolled()[n];
    assert(d.places[j].len() == indexes(all[j]).len());
}

/// What the lock of the table keeps true, whoever has the table: which indices are in use, and which numbers were taken for them.
pub proof fn table_fixed<R: Rng>(id: Tokens, t: Table<R>, p: int, i: int, q: int, l: int, n: int)
    requires id.inv(t), 0 <= p < id.pages, 0 <= i < t.book@@[p].len(), 0 <= q < id.pages, 0 <= l < t.book@@[q].len(), id.before.len() <= n < t.rng.rolled().len(),
    ensures
        t.tokens@.id() == id.used, t.tokens@@ == t.used@, t.book@.id() == id.book, forall|r: int| #[trigger] t.book@@.contains_key(r) <==> 0 <= r < id.pages,
        // each number was given at its place, after those from before the table was made, and is on one page, once
        id.before.len() <= t.book@@[p][i].0 < t.rng.rolled().len(), t.rng.rolled()[t.book@@[p][i].0 as int] == t.book@@[p][i].1,
        p != q || i != l ==> t.book@@[p][i].0 != t.book@@[q][l].0, p == q && i < l ==> t.book@@[p][i].0 < t.book@@[q][l].0,
        // none was passed over but one that was taken before
        exists|r: int, k: int| 0 <= r < id.pages && 0 <= k < t.book@@[r].len() && (#[trigger] t.book@@[r][k]).0 <= n && t.book@@[r][k].1 == t.rng.rolled()[n],
        forall|m: int| 0 <= m < id.before.len() ==> #[trigger] t.rng.rolled()[m] == id.before[m],
{
    assert(was_taken(t.book@@, n as nat, t.rng.rolled()[n]));
    let (r, k) = choose|r: int, k: int| t.book@@.contains_key(r) && 0 <= k < t.book@@[r].len() && (#[trigger] t.book@@[r][k]).0 <= n && t.book@@[r][k].1 == t.rng.rolled()[n];
    assert(t.book@@.contains_key(r));
    assert forall|m: int| 0 <= m < id.before.len() implies #[trigger] t.rng.rolled()[m] == id.before[m] by {
        assert(t.rng.rolled().take(id.before.len() as int)[m] == t.rng.rolled()[m]);
    }
}

/// For each setting of a tunnel its caller's last word holds: what it was opened with, until a call on this tunnel gives another.
pub proof fn chosen_fixed<R>(x: Setup<R>, ops: Seq<(usize, Op)>, k: usize, op: Op, j: int)
    ensures
        chosen(x, seq![], j) == (Settings {
            every: if x.keepalive is Some && x.keepalive->0 > 0 { Some((x.keepalive->0 * 1_000_000_000) as u128) } else { None },
            params: TimerParams {
                keepalive_timeout: RangeInclusive { start: 10_000_000_000, end: 10_000_000_000 },
                new_handshake_timeout: RangeInclusive { start: 15_000_000_000, end: 15_333_000_000 },
                rekey_timeout: RangeInclusive { start: 5_000_000_000, end: 5_333_000_000 },
                rekey_after_time: RangeInclusive { start: 120_000_000_000, end: 120_000_000_000 },
            },
            shared: x.psk,
        }),
        k != j ==> chosen(x, ops.push((k, op)), j) == chosen(x, ops, j),
        k == j ==> chosen(x, ops.push((k, op)), j) == match op {
            Op::SetKeepalive(s) => Settings { every: if s is Some && s->0 > 0 { Some((s->0 * 1_000_000_000) as u128) } else { None }, ..chosen(x, ops, j) },
            Op::SetParams(p) => Settings { params: p, ..chosen(x, ops, j) },
            Op::SetPsk(q) => Settings { shared: q, ..chosen(x, ops, j) },
            _ => chosen(x, ops, j),
        },
{
    assert(ops.push((k, op)).drop_last() =~= ops);
}

/// Where a tunnel keeps them.
pub proof fn settings_fixed<R: Rng>(t: Tunn<R>)
    ensures t.settings() == (Settings { every: t.timers.persistent_keepalive, params: t.timers.params, shared: t.handshake.params.preshared_key }),
{
}

/// Each Offered fact uses the wall reading at setup and at most the elapsed
/// steady time at stamping. Their sum fits the timestamp encoding.
proof fn offered_step(s: State, es: Seq<Event>)
    requires
        s.open, s.wall < horizon(), legal(s, es),
        forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k] is Initiate ==> es[k]->Initiate_reading < horizon()),
        forall|i: int| 0 <= i < s.past.len() ==> (#[trigger] s.past[i] is Offered ==> stampable(s.past[i]->at)),
    ensures
        run(s, es).open, run(s, es).wall == s.wall,
        forall|i: int| 0 <= i < run(s, es).past.len() ==> (#[trigger] run(s, es).past[i] is Offered ==> stampable(run(s, es).past[i]->at)),
    decreases es.len(),
{
    if es.len() == 0 { return; }
    let p = es.drop_last();
    assert forall|k: int| 0 <= k < p.len() && #[trigger] p[k] is Initiate implies p[k]->Initiate_reading < horizon() by {
        assert(p[k] == es[k]);
    }
    offered_step(s, p);
    let (u, e, v) = (run(s, p), es.last(), run(s, es));
    assert(can(u, e));
    assert(!(e is Open));
    assert forall|i: int| 0 <= i < v.past.len() && #[trigger] v.past[i] is Offered implies stampable(v.past[i]->at) by {
        if i < u.past.len() {
            assert(v.past[i] == u.past[i]);
        } else if e is Initiate {
            assert(e->Initiate_reading < horizon());
            assert(v.past[i] == (Fact::Offered { at: date(u, e->Initiate_reading) }));
        } else {
            assert(i == u.past.len() || i == u.past.len() + 1);
            assert(!(v.past[i] is Offered));
        }
    }
}

/// Apply the range proof to any tunnel in any row of the returned trace.
pub proof fn offered_fixed<R: Rng, H: Host>(setups: Seq<Setup<R>>, ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, h0: H, j: int, k: int)
    requires
        opened_right(setups, setups.len() as int, t, h0, t.hosts[0]), run_right(ops, gots, t),
        forall|m: int| 0 <= m < ops.len() ==> (#[trigger] ops[m]).0 < setups.len(),
        forall|m: int| 0 <= m <= ops.len() ==> (#[trigger] t.states[m]).len() == setups.len(),
        0 <= j < setups.len(), 0 <= k <= ops.len(),
    ensures
        t.states[k][j].open, t.states[k][j].wall < horizon(),
        forall|i: int| 0 <= i < t.states[k][j].past.len() ==> (#[trigger] t.states[k][j].past[i] is Offered ==> stampable(t.states[k][j].past[i]->at)),
    decreases k,
{
    hide(answers);
    if k == 0 {
        assert(opens(setups[j], t.opened[j], h0, t.hosts[0]));
        assert(t.states[0][j].past.len() == 0);
    } else {
        offered_fixed(setups, ops, gots, t, h0, j, k - 1);
        assert(call_right(ops, gots, t, k - 1));
        if ops[k - 1].0 == j {
            offered_step(t.states[k - 1][j], t.did[k - 1]);
        } else {
            assert(t.states[k][j] == t.states[k - 1][j]);
        }
    }
}

/// What the claim says of every state of a run, clause by clause.
pub proof fn safe_fixed(l: Seq<Entry<T>>, i: int, a: int, b: int)
    requires always_safe(l), 0 <= i < trace_of::<T>(l).len(), 0 <= a < b < trace_of::<T>(l)[i].past.len(),
    ensures
        ({
            let past = trace_of::<T>(l)[i].past;
            match (past[a], past[b]) {
                // a receive counter is accepted at most once
                (Fact::Took { nth: n, counter: c, age: _ }, Fact::Took { nth: m, counter: d, age: _ }) => n == m ==> c != d,
                // the send counter strictly increases
                (Fact::Sent { nth: n, counter: c, age: _ }, Fact::Sent { nth: m, counter: d, age: _ }) => n == m ==> c < d,
                // the timestamps accepted strictly increase, those sent never go back
                (Fact::Accepted { stamp: c }, Fact::Accepted { stamp: d }) => c < d,
                (Fact::Offered { at: c }, Fact::Offered { at: d }) => c <= d,
                (Fact::Made { nth: n, index: _, ours: _ }, Fact::Made { nth: m, index: _, ours: _ }) => n < m,
                _ => true,
            }
        }),
        ({
            let past = trace_of::<T>(l)[i].past;
            match past[b] {
                // neither counter reaches Reject-After-Messages, no session is used beyond Reject-After-Time, and data is sent only after the
                // peer has shown that it has the keys
                Fact::Took { nth, counter, age } => counter < 0xffff_ffff_ffff_dfff && age <= 180_000_000_000,
                Fact::Sent { nth, counter, age } => counter < 0xffff_ffff_ffff_dfff && age <= 180_000_000_000
                    && exists|k: int| 0 <= k < b && match #[trigger] past[k] {
                        Fact::Made { nth: n, index, ours } => n == nth && ours,
                        Fact::Took { nth: n, counter, age } => n == nth,
                        _ => false,
                    },
                _ => true,
            }
        }),
{
    let s = trace_of::<T>(l)[i];
    assert(holds(s));
    let past = s.past;
    assert(fits(past.take(b), past[b]));
    assert(past.take(b)[a] == past[a]);
    if let Fact::Sent { nth, counter, age } = past[b] {
        let k = choose|k: int| 0 <= k < past.take(b).len() && shows(#[trigger] past.take(b)[k], nth);
        assert(past.take(b)[k] == past[k]);
    }
}

/// And of the indices: none names two things of ours.
pub proof fn indices_fixed(l: Seq<Entry<T>>, i: int, k: u32)
    requires always_safe(l), 0 <= i < trace_of::<T>(l).len(),
    ensures !(trace_of::<T>(l)[i].sessions.contains_key(k) && trace_of::<T>(l)[i].pending.contains_key(k)),
{
    assert(holds(trace_of::<T>(l)[i]));
}

/// A caller holding the table lock can identify the entire reported sequence.
/// The page and receipt equalities follow from the tracked resources at return.
pub proof fn history_fixed<R: Rng>(v: Seq<Tunn<R>>, id: Tokens, g: Table<R>, d: Draws<R>,
    tracked observed: &GhostVarAuth<Seq<u32>>, tracked receipt: &Receipt)
    requires
        id.inv(g), id.pages == v.len(), g.observed@ == *observed, receipt.id() == id.observation,
        receipt@ == d.dice.rolled(), draws_right(d, id.before, journals(v)),
        forall|j: int| 0 <= j < v.len() ==> g.book@@[j] == (#[trigger] v[j]).journal.page@.value()
            && d.places[j] == places(v[j].journal.page@),
    ensures g.rng.rolled() == d.dice.rolled(),
{
    observed.agree(receipt);
    assert forall|p: int, i: int| 0 <= p < id.pages && 0 <= i < g.book@@[p].len()
        implies (#[trigger] g.book@@[p][i]).0 < g.observed@@.len() by {
        assert(g.book@@[p] == v[p].journal.page@.value());
        assert(d.places[p][i] == g.book@@[p][i].0);
        assert(d.places[p][i] < d.dice.rolled().len());
    }
}

/// Exercise the returned receipt against the actual generator under the lock.
/// This also checks the case with no tunnels and hence no pages.
#[verifier::spinoff_prover]
fn read_back<R: Rng>(v: &Vec<Tunn<R>>, table: &IndexTable<R>, Tracked(receipt): Tracked<&Receipt>, Ghost(d): Ghost<Draws<R>>)
    requires
        table.id().pages == v@.len(), receipt.id() == table.id().observation,
        receipt@ == d.dice.rolled(), draws_right(d, table.id().before, journals(v@)),
        forall|j: int| 0 <= j < v@.len() ==> (#[trigger] v@[j]).journal.page@.id() == table.id().book
            && v@[j].journal.page@.key() == j && d.places[j] == places(v@[j].journal.page@),
{
    let n = v.len();
    let tracked mut turn = Turn::begin();
    let (g, lock) = table.0.lock(Tracked(&mut turn));
    for j in 0..n
        invariant
            n == v@.len(), table.id().inv(g), table.id().pages == n,
            forall|k: int| 0 <= k < n ==> (#[trigger] v@[k]).journal.page@.id() == table.id().book && v@[k].journal.page@.key() == k,
            forall|k: int| 0 <= k < j ==> g.book@@[k] == (#[trigger] v@[k]).journal.page@.value(),
    {
        let x = &v[j];
        proof { x.journal.page.borrow().agree(g.book.borrow()); }
    }
    proof {
        history_fixed(v@, table.id(), g, d, g.observed.borrow(), receipt);
        assert(g.rng.rolled() == d.dice.rolled());
    }
    lock.unlock(g, Tracked(&mut turn));
}

/// The claim, with its premises, in full: a caller that knows no more than this can run it.
#[verifier::spinoff_prover]
pub fn theorem_stated<D: Dice, O: Outside>(host: &mut AsHost<O>, indices: AsRng<D>, setups: Vec<Setup<AsRng<D>>>, ops: Vec<(usize, Op)>)
    -> (r: (Vec<Tunn<AsRng<D>>>, Vec<Got>, Ghost<Trace<AsHost<O>, AsRng<D>>>, Ghost<Draws<AsRng<D>>>, IndexTable<AsRng<D>>, Tracked<Receipt>))
    requires forall|k: int| 0 <= k < ops@.len() ==> (#[trigger] ops@[k]).0 < setups@.len() && (ops@[k].1 is Outgoing ==> ops@[k].1->packet@.len() <= 65535),
    ensures
        r.0@.len() == setups@.len(), r.2@.opened.len() == setups@.len(),
        forall|k: int| 0 <= k <= ops@.len() ==> (#[trigger] r.2@.states[k]).len() == setups@.len(),
        opened_right(setups@, setups@.len() as int, r.2@, *old(host), r.2@.hosts[0]), r.2@.hosts[0].0.secrets() == old(host).0.secrets(),
        run_right(ops@, r.1@, r.2@), r.2@.hosts.last() == *host,
        concrete_run(ops@, r.1@, r.2@, r.0@),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).handshake.last_rtt is None,
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).settings() == chosen(setups@[j], seq![], j),
        forall|j: int| 0 <= j < setups@.len() ==> logged((#[trigger] r.0@[j]).journal, r.2@.opened[j], theirs(ops@, r.2@.did, j)),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).journal.state() == r.2@.states.last()[j],
        forall|j: int| 0 <= j < setups@.len() ==> always_safe((#[trigger] r.0@[j]).journal.log@@),
        forall|j: int| 0 <= j < setups@.len() ==> is_behavior::<T>(trace_of::<T>((#[trigger] r.0@[j]).journal.log@@), ()),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).ready(*host),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).settings() == chosen(setups@[j], ops@, j),
        draws_right(r.3@, indices.0.gave(), Seq::new(setups@.len(), |j: int| r.0@[j].journal.events())),
        r.4.id().before == indices.0.gave(), r.4.id().pages == setups@.len(),
        r.5@.id() == r.4.id().observation, r.5@@ == r.3@.dice.0.gave(),
        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).handshake.index_table.id() == r.4.id()
            && r.0@[j].journal.page@.id() == r.4.id().book && r.0@[j].journal.page@.key() == j
            && r.3@.places[j] == places(r.0@[j].journal.page@),
{
    hide(always_safe);
    hide(run_right);
    hide(concrete_run);
    hide(opened_right);
    hide(logged);
    hide(draws_right);
    hide(places);
    hide(chosen);
    hide(theirs);
    hide(IndexTable::id);
    hide(is_behavior);
    hide(Tunn::ready);
    hide(Tunn::settings);
    let ghost (n, m) = (setups@.len(), ops@.len());
    let r = theorem_exec_wg(host, indices, setups, ops);
    // Exercise the public contract as a client, with no premise on the width.
    proof {
        let t = r.2@;
        assert(t.states.len() == m + 1 && t.opened.len() == n) by { reveal(run_right); }
        assert(t.states[m as int].len() == n);
        assert(all_apart(t.states[m as int])) by { reveal(run_right); }
        assert(r.3@.places.len() == n) by { reveal(draws_right); }
        if n >= 2 {
            assert(r.0@[0].s() == t.states[m as int][0]);
            assert(r.0@[1].s() == t.states[m as int][1]);
            assert(apart(r.0@[0].s(), r.0@[1].s()));
            assert(r.0@[0].handshake.index_table.id() == r.0@[1].handshake.index_table.id());
            assert(r.0@[0].handshake.index_table.id().before == indices.0.gave());
            assert(r.0@[0].handshake.index_table.id().before.len() == indices.0.gave().len());
            assert(r.0@[0].handshake.index_table.id().pages == n);
            assert(r.0@[0].journal.page@.key() == 0);
            assert(r.3@.places[0] == places(r.0@[0].journal.page@));
        }
    }
    assert(journals(r.0@) =~= Seq::new(setups@.len(), |j: int| r.0@[j].journal.events()));
    read_back(&r.0, &r.4, Tracked(r.5.borrow()), r.3);
    r
}

/// The full concrete history is tied to the model rows and ends at the actual return value.
pub proof fn concrete_fixed<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, v: Seq<Tunn<R>>, s: Seq<State>, h: H)
    ensures
        snapshot(v, s, h) == (v.len() == s.len() && forall|j: int| 0 <= j < v.len() ==>
            (#[trigger] v[j]).ready(h) && v[j].journal.state() == s[j]),
        concrete_run(ops, gots, t, v) == ({
            &&& t.tunnels.len() == gots.len() + 1 && t.tunnels.last() == v
            &&& forall|k: int| 0 <= k <= gots.len() ==> #[trigger] snapshot(t.tunnels[k], t.states[k], t.hosts[k])
            &&& forall|k: int| 0 <= k < gots.len() ==>
                #[trigger] concrete_step(t.tunnels[k], t.tunnels[k + 1], ops[k], gots[k], t.did[k], t.hosts[k], t.hosts[k + 1])
        }),
{
    hide(Tunn::ready);
    hide(concrete_step);
}

/// Restate a step without moves_on or stays. The refusal frame compares the entire record.
pub proof fn step_fixed<R: Rng, H: Host>(v: Seq<Tunn<R>>, w: Seq<Tunn<R>>, request: (usize, Op), got: Got,
    es: Seq<Event>, h0: H, h1: H)
    ensures
        concrete_step(v, w, request, got, es, h0, h1) == ({
            let j = request.0 as int;
            let (a, b) = (v[j], w[j]);
            &&& j < v.len() && w == v.update(j, b)
            &&& b.went(a, h0, h1) && b.journal.events().skip(a.journal.events().len() as int) == es
            &&& b.settings() == tuned(a.settings(), request.1)
            &&& got matches Got::Handled(TunnResult::Err(_)) ==> b == (Tunn { journal: b.journal, ..a })
            &&& b.session_counter == if request.1 is Incoming && (es[0] is Respond || es[0] is Complete) {
                super::contracts::further(a.session_counter, a.current)
            } else { a.session_counter as int }
            &&& b.handshake.last_rtt == if request.1 is Incoming && es[0] is Complete {
                let sent = attempt_sent(a, es[0]->Complete_m.receiver);
                Some((elapsed(h1.clock(), sent as nat, 0) / 1_000_000 % 0x1_0000_0000) as u32)
            } else { a.handshake.last_rtt }
        }),
{
    hide(Tunn::went);
    hide(Tunn::settings);
    hide(tuned);
    let a = v[request.0 as int];
    let n = a.session_counter;
    assert(ring::searched(n, a.current) == super::contracts::further(n, a.current)) by {
        if n == usize::MAX { } else if n + 1 == usize::MAX { }
    }
    if es[0] is Complete {
        let i = es[0]->Complete_m.receiver;
        assert(a.handshake.sent_at(i) == attempt_sent(a, i) as nat);
    }
}

/// A client can apply the direct entry guarantees at any call in the device run.
pub proof fn device_call_fixed<R: Rng, H: Host>(ops: Seq<(usize, Op)>, gots: Seq<Got>, t: Trace<H, R>, v: Seq<Tunn<R>>, k: int, i: u32)
    requires run_right(ops, gots, t), concrete_run(ops, gots, t, v), 0 <= k < ops.len(),
    ensures ({
        let j = ops[k].0 as int;
        let (a, b) = (t.tunnels[k][j], t.tunnels[k + 1][j]);
        &&& j < t.tunnels[k].len() && t.tunnels[k + 1] == t.tunnels[k].update(j, b)
        &&& a.ready(t.hosts[k]) && b.ready(t.hosts[k + 1]) && b.went(a, t.hosts[k], t.hosts[k + 1]) && b.done(a) == t.did[k]
        &&& a.s() == t.states[k][j] && b.s() == t.states[k + 1][j]
        &&& gots[k] matches Got::Handled(TunnResult::Err(_)) ==> b == (Tunn { journal: b.journal, ..a })
        &&& a.s().pending.contains_key(i) && b.s().pending.contains_key(i) ==> attempt_sent(b, i) == attempt_sent(a, i)
        &&& t.did[k].len() > 0 && t.did[k].last() is Initiate ==>
            b.handshake.state is InitSent && b.handshake.state->InitSent_0.time_sent.t == t.hosts[k + 1].clock()
        &&& b.handshake.last_rtt == if ops[k].1 is Incoming && t.did[k][0] is Complete {
            let sent = attempt_sent(a, t.did[k][0]->Complete_m.receiver);
            Some(((t.hosts[k + 1].clock() - sent) / 1_000_000 % 0x1_0000_0000) as u32)
        } else { a.handshake.last_rtt }
    }),
{
    hide(Tunn::ok);
    hide(Tunn::went);
    hide(Tunn::settings);
    hide(tuned);
    hide(call_right);
    let j = ops[k].0 as int;
    let (a, b) = (t.tunnels[k][j], t.tunnels[k + 1][j]);
    assert(snapshot(t.tunnels[k], t.states[k], t.hosts[k]));
    assert(snapshot(t.tunnels[k + 1], t.states[k + 1], t.hosts[k + 1]));
    assert(concrete_step(t.tunnels[k], t.tunnels[k + 1], ops[k], gots[k], t.did[k], t.hosts[k], t.hosts[k + 1]));
    send_time_fixed(a, b, t.hosts[k], t.hosts[k + 1], i);
    if ops[k].1 is Incoming && t.did[k][0] is Complete {
        let es = t.did[k];
        let index = es[0]->Complete_m.receiver;
        reveal(call_right);
        assert(call_right(ops, gots, t, k));
        assert(es.len() == 1);
        assert(can(a.s(), es[0]));
        assert(a.s().pending.contains_key(index));
        attempts_fixed(a, t.hosts[k]);
        assert(a.handshake.sent_at(index) == attempt_sent(a, index));
        assert(attempt_sent(a, index) <= t.hosts[k].clock() <= t.hosts[k + 1].clock());
    }
}

} // verus!
