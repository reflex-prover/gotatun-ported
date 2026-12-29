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
//! The contracts of the public functions and of the host, said a second time. The claim runs them in one driver (`run.rs`); this file
//! holds for any caller, and fails if a contract is weakened or a precondition is strengthened there.
use std::collections::HashSet;
use vstd::prelude::*;
use vstd::resource::map::GhostSubmap;
use vstd::resource::set::GhostSingleton;
use crate::protocol::ghost_log_core::*;
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::messages::*;
use crate::protocol::WireGuard::state::*;
use super::errors::{why, WireGuardError};
use super::handshake::{parse_handshake_anon, HalfHandshake, HandshakeState};
use super::host::{Host, Rng};
use super::index_table::{Index, IndexTable, Page, Receipt};
use super::journal::*;
use super::lock::Turn;
use super::notes::{counted, octets_got, octets_out, octets_shaken};
use super::packet::*;
use super::psk::PresharedKey;
use super::run::{answers, call, opens, Got, Op, Setup};
use super::time::{Duration, Instant, RangeInclusive};
use super::timers::*;
use super::tunn::*;
use super::x25519::{PublicKey, StaticSecret};

verus! {

// ---- the host ----

/// What the host's functions are trusted to do: `Host`, written out.
pub trait Outside: Sized {
    spec fn read(&self) -> nat;
    spec fn looked(&self) -> nat;
    spec fn secrets(&self) -> Seq<Bytes>;
    spec fn days(&self) -> Seq<nat>;
    fn steady(&mut self) -> (t: Duration)
        ensures
            old(self).read() <= t, self.read() == t, t < 0x2000_0000_0000_0000 * 1_000_000_000, self.looked() == old(self).looked() + 1,
            self.secrets() == old(self).secrets(), self.days() == old(self).days();
    fn wall(&mut self) -> (t: Duration)
        ensures
            t < 0x2000_0000_0000_0000 * 1_000_000_000, self.days() == old(self).days().push(t as nat), self.read() == old(self).read(),
            self.looked() == old(self).looked(), self.secrets() == old(self).secrets();
    fn draw(&mut self) -> (s: [u8; 32])
        ensures
            self.secrets() == old(self).secrets().push(s@), self.read() == old(self).read(), self.looked() == old(self).looked(), self.days() == old(self).days();
    fn blake(a: &[u8], b: &[u8]) -> (h: [u8; 32]) ensures h@ == hash(a@ + b@);
    fn hmac_one(key: &[u8], a: &[u8]) -> (h: [u8; 32]) ensures h@ == hmac(key@, a@);
    fn hmac_two(key: &[u8], a: &[u8], b: &[u8]) -> (h: [u8; 32]) ensures h@ == hmac(key@, a@ + b@);
    fn keyed(key: &[u8], a: &[u8]) -> (h: [u8; 16]) ensures h@ == mac(key@, a@);
    fn agree(secret: &[u8; 32], public: &[u8; 32]) -> (s: [u8; 32]) ensures s@ == dh(secret@, public@);
    fn public(secret: &[u8; 32]) -> (p: [u8; 32]) ensures p@ == public_of(secret@);
    fn encrypt(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (c: Vec<u8>)
        ensures c@ == seal(key@, nonce@, data@, aad@), c@.len() == data@.len() + 16;
    fn decrypt(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>)
        ensures
            p matches Some(p) ==> open(key@, nonce@, data@, aad@) == Some(p@) && p@.len() + 16 == data@.len(),
            p is None ==> open(key@, nonce@, data@, aad@) is None;
    fn xdecrypt(key: &[u8; 32], nonce: &[u8; 24], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>)
        ensures
            p matches Some(p) ==> xopen(key@, nonce@, data@, aad@) == Some(p@) && p@.len() + 16 == data@.len(),
            p is None ==> xopen(key@, nonce@, data@, aad@) is None;
}

/// Such a host is one that the port accepts: the port asks no more of it.
pub struct AsHost<O>(pub O);
impl<O: Outside> Host for AsHost<O> {
    open spec fn clock(&self) -> nat { self.0.read() }
    open spec fn looks(&self) -> nat { self.0.looked() }
    open spec fn drawn(&self) -> Seq<Bytes> { self.0.secrets() }
    open spec fn dates(&self) -> Seq<nat> { self.0.days() }
    fn now(&mut self) -> (t: Duration) { self.0.steady() }
    fn system_time(&mut self) -> (t: Duration) { self.0.wall() }
    fn random_secret(&mut self) -> (s: [u8; 32]) { self.0.draw() }
    fn b2s_hash(data1: &[u8], data2: &[u8]) -> (h: [u8; 32]) { O::blake(data1, data2) }
    fn b2s_hmac(key: &[u8], data1: &[u8]) -> (h: [u8; 32]) { O::hmac_one(key, data1) }
    fn b2s_hmac2(key: &[u8], data1: &[u8], data2: &[u8]) -> (h: [u8; 32]) { O::hmac_two(key, data1, data2) }
    fn b2s_keyed_mac_16(key: &[u8], data1: &[u8]) -> (h: [u8; 16]) { O::keyed(key, data1) }
    fn x25519(secret: &[u8; 32], public: &[u8; 32]) -> (s: [u8; 32]) { O::agree(secret, public) }
    fn x25519_public(secret: &[u8; 32]) -> (p: [u8; 32]) { O::public(secret) }
    fn seal(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (c: Vec<u8>) { O::encrypt(key, nonce, data, aad) }
    fn open(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>) { O::decrypt(key, nonce, data, aad) }
    fn xopen(key: &[u8; 32], nonce: &[u8; 24], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>) { O::xdecrypt(key, nonce, data, aad) }
}

/// And the port's host is such a host: the trait says no less.
pub struct FromHost<H>(pub H);
impl<H: Host> Outside for FromHost<H> {
    open spec fn read(&self) -> nat { self.0.clock() }
    open spec fn looked(&self) -> nat { self.0.looks() }
    open spec fn secrets(&self) -> Seq<Bytes> { self.0.drawn() }
    open spec fn days(&self) -> Seq<nat> { self.0.dates() }
    fn steady(&mut self) -> (t: Duration) { self.0.now() }
    fn wall(&mut self) -> (t: Duration) { self.0.system_time() }
    fn draw(&mut self) -> (s: [u8; 32]) { self.0.random_secret() }
    fn blake(a: &[u8], b: &[u8]) -> (h: [u8; 32]) { H::b2s_hash(a, b) }
    fn hmac_one(key: &[u8], a: &[u8]) -> (h: [u8; 32]) { H::b2s_hmac(key, a) }
    fn hmac_two(key: &[u8], a: &[u8], b: &[u8]) -> (h: [u8; 32]) { H::b2s_hmac2(key, a, b) }
    fn keyed(key: &[u8], a: &[u8]) -> (h: [u8; 16]) { H::b2s_keyed_mac_16(key, a) }
    fn agree(secret: &[u8; 32], public: &[u8; 32]) -> (s: [u8; 32]) { H::x25519(secret, public) }
    fn public(secret: &[u8; 32]) -> (p: [u8; 32]) { H::x25519_public(secret) }
    fn encrypt(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (c: Vec<u8>) { H::seal(key, nonce, data, aad) }
    fn decrypt(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>) { H::open(key, nonce, data, aad) }
    fn xdecrypt(key: &[u8; 32], nonce: &[u8; 24], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>) { H::xopen(key, nonce, data, aad) }
}

/// What a source of random numbers is trusted to do: `Rng`, written out.
pub trait Dice: Sized {
    spec fn tries(&self, taken: Set<u32>) -> nat;
    spec fn gave(&self) -> Seq<u32>;
    fn roll(&mut self) -> (v: u32)
        ensures
            self.gave() == old(self).gave().push(v),
            forall|taken: Set<u32>| #![trigger self.tries(taken)] taken.len() < 0x1_0000_0000 && taken.contains(v) ==> self.tries(taken) < old(self).tries(taken);
    fn none_left(used: &HashSet<u32>)
        requires used@.len() >= 0x1_0000_0000,
        ensures false;
    fn between(&mut self, start: Duration, end: Duration) -> (d: Duration)
        requires start <= end,
        ensures start <= d <= end, self.gave() == old(self).gave();
}

pub struct AsRng<D>(pub D);
impl<D: Dice> Rng for AsRng<D> {
    open spec fn misses(&self, taken: Set<u32>) -> nat { self.0.tries(taken) }
    open spec fn rolled(&self) -> Seq<u32> { self.0.gave() }
    fn next_u32(&mut self) -> (v: u32) {
        let ghost d = self.0;
        let v = self.0.roll();
        assert forall|taken: Set<u32>| #![trigger self.misses(taken)] taken.len() < 0x1_0000_0000 && taken.contains(v) implies self.misses(taken) < old(self).misses(taken) by {
            assert(self.0.tries(taken) < d.tries(taken));
        }
        v
    }
    fn exhausted(used: &HashSet<u32>) { D::none_left(used); }
    fn random_range(&mut self, start: Duration, end: Duration) -> (d: Duration) { self.0.between(start, end) }
}

pub struct FromRng<R>(pub R);
impl<R: Rng> Dice for FromRng<R> {
    open spec fn tries(&self, taken: Set<u32>) -> nat { self.0.misses(taken) }
    open spec fn gave(&self) -> Seq<u32> { self.0.rolled() }
    fn roll(&mut self) -> (v: u32) {
        let ghost d = self.0;
        let v = self.0.next_u32();
        assert forall|taken: Set<u32>| #![trigger self.tries(taken)] taken.len() < 0x1_0000_0000 && taken.contains(v) implies self.tries(taken) < old(self).tries(taken) by {
            assert(self.0.misses(taken) < d.misses(taken));
        }
        v
    }
    fn none_left(used: &HashSet<u32>) { R::exhausted(used); }
    fn between(&mut self, start: Duration, end: Duration) -> (d: Duration) { self.0.random_range(start, end) }
}

// ---- a tunnel ----

/// The host after a function that at most looks at the clock, once: no key drawn, no other clock read.
pub open spec fn one_look<H: Host>(a: H, b: H) -> bool {
    a.clock() <= b.clock() && b.looks() <= a.looks() + 1 && b.drawn() == a.drawn() && b.dates() == a.dates()
}

/// What the caller has chosen stays as it is: the keepalive's interval, the timers' tuning, and the preshared key.
pub open spec fn as_chosen<R: Rng>(a: Tunn<R>, b: Tunn<R>) -> bool {
    &&& b.timers.persistent_keepalive == a.timers.persistent_keepalive && b.timers.params == a.timers.params
    &&& b.handshake.params.preshared_key == a.handshake.params.preshared_key
}

/// Where the search for a slot is after one session more: one slot further, or two if it came past the slot of the session in use.
pub open spec fn further(at: usize, current: usize) -> int { (at + if at as int % 8 == current as int % 8 { 2int } else { 1 }) % (usize::MAX + 1) }

/// No session was made, and no answer came: the search is where it was, and so is the time that the last answer took.
pub open spec fn none_made<R: Rng>(a: Tunn<R>, b: Tunn<R>) -> bool { b.session_counter == a.session_counter && b.handshake.last_rtt == a.handshake.last_rtt }

/// When the attempt that this index names was sent.
pub open spec fn attempt_sent<R: Rng>(t: Tunn<R>, index: u32) -> int {
    if t.handshake.state is InitSent && t.handshake.state->InitSent_0.local_index.value == index { t.handshake.state->InitSent_0.time_sent.t as int }
    else { t.handshake.previous->InitSent_0.time_sent.t as int }
}

/// A new tunnel has counted nothing.
pub fn tunnel_new<R: Rng, H: Host>(x: Setup<R>, table: IndexTable<R>, host: &mut H, Tracked(page): Tracked<Page>) -> (t: Tunn<R>)
    requires page.id() == table.id().book, page.value().len() == 0,
    ensures
        t.ready(*host), t.journal.events().len() == 1, opens(x, t.journal.events()[0], *old(host), *host), host.drawn() == old(host).drawn(),
        t.journal.state() == advance(initial(), t.journal.events()[0]), t.handshake.index_table.id() == table.id(), t.journal.page@ == page,
        t.journal.received@@ == seq![inputs(t.journal.events()[0])], t.journal.sent@@.len() == 0,
        // the time of day is what the wall clock said, once
        host.dates() == old(host).dates().push(t.journal.events()[0]->wall), host.looks() == old(host).looks() + 2,
        t.timers.persistent_keepalive == nanoseconds(x.keepalive), t.timers.params == usual_params(), t.handshake.params.preshared_key == x.psk,
        t.session_counter == 0, t.current == 0, t.tx_bytes == 0, t.rx_bytes == 0, t.handshake.last_rtt is None,
{
    let t = Tunn::new_with_rng(x.secret, x.peer, x.psk, x.keepalive, table, x.jitter, host, Tracked(page));
    assert(t.journal.events() =~= seq![t.journal.events()[0]]);
    assert(ins(t.journal.events()) =~= seq![inputs(t.journal.events()[0])]);
    t
}

/// A message arrives. One that is refused changes nothing of the tunnel but its log. A session that is made moves the search for a slot on, and an
/// answer to an attempt says how long it took, in milliseconds.
pub fn tunnel_takes<R: Rng, H: Host>(t: &mut Tunn<R>, m: WgKind, host: &mut H) -> (r: TunnResult)
    requires old(t).ready(*old(host)),
    ensures
        t.ready(*host), t.ran(*old(t), *old(host), *host), took(old(t).s(), m@, t.done(*old(t)), r),
        r is Err ==> t.handshake == old(t).handshake && t.sessions == old(t).sessions && t.current == old(t).current && t.session_counter == old(t).session_counter
            && t.packet_queue == old(t).packet_queue && t.timers == old(t).timers && t.tx_bytes == old(t).tx_bytes && t.rx_bytes == old(t).rx_bytes
            && t.jitter_rng == old(t).jitter_rng && t.turn == old(t).turn,
        t.session_counter == match t.done(*old(t))[0] {
            Event::Respond { m, index, secret, lost, gone } => further(old(t).session_counter, old(t).current),
            Event::Complete { m, gone } => further(old(t).session_counter, old(t).current),
            _ => old(t).session_counter as int,
        },
        t.handshake.last_rtt == match t.done(*old(t))[0] {
            Event::Complete { m, gone } => Some(((host.clock() - attempt_sent(*old(t), m.receiver)) / 1_000_000 % 0x1_0000_0000) as u32),
            _ => old(t).handshake.last_rtt,
        },
{
    Tunn::handle_incoming_packet(t, m, host)
}

/// The caller sends a packet of the size that an IP packet can have.
pub fn tunnel_sends<R: Rng, H: Host>(t: &mut Tunn<R>, p: Packet, mtu: u16, host: &mut H) -> (r: Option<WgKind>)
    requires old(t).ready(*old(host)), p@.len() <= 0xffff,
    ensures t.ready(*host), t.ran(*old(t), *old(host), *host), sent_or_waits(old(t).s(), From::Caller { packet: p@, mtu: mtu as nat }, t.done(*old(t)), r),
        none_made(*old(t), *t),
{
    let ghost from = From::Caller { packet: p@, mtu: mtu as nat };
    Tunn::handle_outgoing_packet(t, p, mtu, Ghost(from), host)
}

/// The caller sends a packet of any size as it is, or has it back.
pub fn tunnel_sends_raw<R: Rng, H: Host>(t: &mut Tunn<R>, p: Packet, host: &H) -> (r: Result<WgData, Packet>)
    requires old(t).ready(*host),
    ensures
        t.ready(*host), as_chosen(*old(t), *t), t.handshake.index_table.id() == old(t).handshake.index_table.id(),
        can_send(old(t).s()) ==> r is Ok && t.journal.did(old(t).journal, seq![Event::Send { from: From::Raw { packet: p@ } }])
            && ({
                let x = old(t).s().sessions[old(t).s().current->0];
                r->Ok_0@ == (Data { receiver: x.peer, counter: x.sent as u64, packet: aead(x.send, x.sent as u64, p@, seq![]) })
            }),
        !can_send(old(t).s()) ==> r == Err::<WgData, Packet>(p) && *t == *old(t), t.handshake == old(t).handshake, none_made(*old(t), *t),
{
    hide(Journal::did);
    let ghost (s0, from) = (old(t).s(), From::Raw { packet: p@ });
    let r = Tunn::encapsulate_with_session::<H>(t, p, Ghost(from));
    proof {
        if can_send(s0) {
            let m = outputs(s0, Event::Send { from });
            assert(m[0] == Msg::Net(Wire::Data(r->Ok_0@)));
        }
    }
    r
}

/// The caller goes on with the packets that wait, until it gets `None`.
pub fn tunnel_sends_waiting<R: Rng, H: Host>(t: &mut Tunn<R>, mtu: u16, host: &mut H) -> (r: Option<WgKind>)
    requires old(t).ready(*old(host)),
    ensures
        t.ready(*host), t.ran(*old(t), *old(host), *host),
        old(t).s().waiting.len() == 0 ==> r is None && *t == (Tunn { packet_queue: t.packet_queue, ..*old(t) }) && t.packet_queue@.len() == 0,
        old(t).s().waiting.len() > 0 ==> sent_or_waits(old(t).s(), From::Queue { mtu: mtu as nat }, t.done(*old(t)), r),
        none_made(*old(t), *t),
{
    Tunn::next_queued_packet(t, mtu, host)
}

/// A data message is opened under its session, without the timers of the packets inside.
pub fn tunnel_opens<R: Rng, H: Host>(t: &mut Tunn<R>, m: WgData, host: &H) -> (r: Result<Packet, WireGuardError>)
    requires old(t).ready(*host),
    ensures
        t.ready(*host), as_chosen(*old(t), *t), t.handshake.index_table.id() == old(t).handshake.index_table.id(),
        judge_data(old(t).s(), m@) matches Ok(p) ==> r is Ok && r->Ok_0@ == p && t.journal.did(old(t).journal, seq![Event::Deliver { m: m@ }]),
        judge_data(old(t).s(), m@) matches Err(y) ==> r is Err && why(r->Err_0) == Some(y) && *t == *old(t),
        t.handshake == old(t).handshake, none_made(*old(t), *t),
{
    hide(Tunn::ok);
    hide(Journal::did);
    hide(judge_data);
    Tunn::decapsulate_with_session::<H>(t, m)
}

pub fn tunnel_asks<R: Rng, H: Host>(t: &mut Tunn<R>, force: bool, host: &mut H) -> (r: Option<WgHandshakeInit>)
    requires old(t).ready(*old(host)),
    ensures
        t.ready(*host), t.ran(*old(t), *old(host), *host),
        !force && old(t).s().trying is Some ==> r is None && *t == *old(t),
        force || old(t).s().trying is None ==> r is Some && initiates(old(t).s(), t.done(*old(t)), Some(WgKind::HandshakeInit(r->Some_0))),
        none_made(*old(t), *t),
{
    Tunn::format_handshake_initiation(t, force, host)
}

pub fn tunnel_timers<R: Rng, H: Host>(t: &mut Tunn<R>, host: &mut H) -> (r: Result<Option<WgKind>, WireGuardError>)
    requires old(t).ready(*old(host)),
    ensures t.ready(*host), t.ran(*old(t), *old(host), *host), timers_ran(old(t).s(), t.done(*old(t)), r), none_made(*old(t), *t),
{
    Tunn::update_timers(t, host)
}

pub fn tunnel_resets<R: Rng, H: Host>(t: &mut Tunn<R>, host: &mut H)
    requires old(t).ready(*old(host)),
    ensures t.ready(*host), t.ran(*old(t), *old(host), *host), t.done(*old(t)) == seq![Event::Reset { reading: host.clock() }],
        none_made(*old(t), *t),
{
    Tunn::reset(t, host);
}

/// New keys: every session and every handshake under way is over.
pub fn tunnel_keys<R: Rng, H: Host>(t: &mut Tunn<R>, secret: StaticSecret, public: PublicKey, host: &H)
    requires old(t).ready(*host), public@ == public_of(secret@),
    ensures t.ready(*host), t.ran(*old(t), *host, *host), t.done(*old(t)) == seq![Event::SetKey { secret: secret@, public: public@ }],
        none_made(*old(t), *t),
{
    Tunn::set_static_private(t, secret, public, host);
}

/// The preshared key is what the caller gave, all of it or none, and the other settings stay.
pub fn tunnel_shared_key<R: Rng, H: Host>(t: &mut Tunn<R>, psk: Option<PresharedKey>, host: &H)
    requires old(t).ready(*host),
    ensures
        t.ready(*host), t.went(*old(t), *host, *host), t.done(*old(t)).len() == 1,
        t.done(*old(t))[0] == (Event::SetPsk { psk: if psk is Some { psk->Some_0.0@ } else { zeros(32) } }),
        t.handshake.params.preshared_key == psk, t.timers.persistent_keepalive == old(t).timers.persistent_keepalive, t.timers.params == old(t).timers.params,
        none_made(*old(t), *t),
{
    Tunn::set_preshared_key(t, psk, host);
}

/// Any call, as an `Op`.
pub fn tunnel_call<R: Rng, H: Host>(t: &mut Tunn<R>, op: Op, host: &mut H) -> (got: Got)
    requires old(t).ready(*old(host)), op is Outgoing ==> op->packet@.len() <= 0xffff,
    ensures
        t.ready(*host), t.went(*old(t), *old(host), *host), answers(old(t).s(), op, t.done(*old(t)), got),
        got matches Got::Handled(TunnResult::Err(_)) ==> *t == (Tunn { journal: t.journal, ..*old(t) }),
        t.timers.persistent_keepalive == if op is SetKeepalive { nanoseconds(op->SetKeepalive_0) } else { old(t).timers.persistent_keepalive },
        t.timers.params == if op is SetParams { op->SetParams_0 } else { old(t).timers.params },
        t.handshake.params.preshared_key == if op is SetPsk { op->SetPsk_0 } else { old(t).handshake.params.preshared_key },
        !(op is Incoming) ==> none_made(*old(t), *t),
        op is Incoming ==> t.handshake.last_rtt == match t.done(*old(t))[0] {
            Event::Complete { m, gone } => Some(((host.clock() - attempt_sent(*old(t), m.receiver)) / 1_000_000 % 0x1_0000_0000) as u32),
            _ => old(t).handshake.last_rtt,
        },
{
    call(t, op, host)
}

/// What the caller asks a tunnel without changing it: whether the handshake was given up.
pub fn tunnel_over<R: Rng>(t: &Tunn<R>) -> (r: bool)
    requires t.ok(),
    ensures r == t.s().gave_up,
{
    Tunn::is_expired(t)
}

/// How long ago the current session was made, by the reading that this call takes.
pub fn tunnel_since<R: Rng, H: Host>(t: &Tunn<R>, host: &mut H) -> (r: Option<Duration>)
    requires t.ready(*old(host)),
    ensures
        t.ready(*host), one_look(*old(host), *host), r is Some == (t.s().current is Some),
        r is Some ==> r->0 == elapsed(host.clock(), t.s().zero, t.s().clock) - t.s().established,
{
    Tunn::time_since_last_handshake(t, host)
}

/// Whether there is a current session, younger than its deadline by the reading that this call takes; and what the deadline is.
pub fn tunnel_active<R: Rng, H: Host>(t: &Tunn<R>, host: &mut H) -> (r: bool)
    requires t.ready(*old(host)),
    ensures
        t.ready(*host), one_look(*old(host), *host),
        r == (t.s().current is Some && elapsed(host.clock(), t.s().zero, t.s().clock) - t.s().sessions[t.s().current->0].since < t.timers.rekey_after_time),
        t.timers.params.rekey_after_time.start <= t.timers.rekey_after_time <= t.timers.params.rekey_after_time.end
            || t.timers.params.rekey_after_time.end <= t.timers.rekey_after_time <= t.timers.params.rekey_after_time.start,
{
    Tunn::has_active_session(t, host)
}

/// So many seconds, or none for none and for 0.
pub open spec fn nanoseconds(seconds: Option<u16>) -> Option<Duration> {
    if seconds is Some && seconds->0 > 0 { Some((seconds->0 * 1_000_000_000) as u128) } else { None }
}

/// What the caller chose is what it is told: of a preshared key, whether there is one, and which.
pub fn tunnel_settings<R: Rng>(t: &Tunn<R>, Ghost(every): Ghost<Option<u16>>) -> (r: (Option<u16>, &TimerParams, Option<&PresharedKey>))
    requires t.ok(), t.timers.persistent_keepalive == nanoseconds(every),
    ensures
        r.0 == if every == Some(0u16) { None } else { every }, *r.1 == t.timers.params,
        r.2 is Some == (t.handshake.params.preshared_key is Some), r.2 is Some ==> *(r.2->0) == t.handshake.params.preshared_key->0,
        r.2 is Some ==> (r.2->0).0@ == t.s().id.psk, r.2 is None ==> t.s().id.psk == zeros(32),
{
    (Tunn::persistent_keepalive(t), Tunn::timer_params(t), Tunn::preshared_key(t))
}

pub fn tunnel_statistics<R: Rng, H: Host>(t: &Tunn<R>, host: &mut H) -> (r: (Option<Duration>, usize, usize, Option<u32>))
    requires t.ready(*old(host)),
    ensures
        t.ready(*host), one_look(*old(host), *host), r.0 is Some == (t.s().current is Some),
        r.0 is Some ==> r.0->0 == elapsed(host.clock(), t.s().zero, t.s().clock) - t.s().established,
        // the octets of all messages that went out; those of the handshake messages that were taken, and of the packets that the caller got
        r.1 == octets_out(t.journal.sent@@) as int % (usize::MAX + 1), r.2 == (octets_shaken(t.journal.events()) + octets_got(t.journal.sent@@)) as int % (usize::MAX + 1),
        r.1 == t.tx_bytes && r.2 == t.rx_bytes && r.3 == t.handshake.last_rtt,
{
    proof { reveal(counted); }
    Tunn::stats(t, host)
}

/// The timers' tuning is what the caller gave, and changes nothing that the log speaks of.
pub fn tunnel_tunes<R: Rng, H: Host>(t: &mut Tunn<R>, params: TimerParams, host: &H)
    requires old(t).ready(*host),
    ensures
        t.ready(*host), t.journal == old(t).journal, t.handshake == old(t).handshake, t.timers.params == params,
        t.timers.persistent_keepalive == old(t).timers.persistent_keepalive, none_made(*old(t), *t),
{
    Tunn::dangerously_set_timer_params(t, params);
}

/// So is the interval of the keepalive.
pub fn tunnel_keeps_alive<R: Rng, H: Host>(t: &mut Tunn<R>, every: Option<u16>, host: &H)
    requires old(t).ready(*host),
    ensures
        t.ready(*host), t.journal == old(t).journal, t.handshake == old(t).handshake, t.timers.persistent_keepalive == nanoseconds(every),
        t.timers.params == old(t).timers.params, none_made(*old(t), *t),
{
    Tunn::set_persistent_keepalive(t, every);
}

/// The tuning that a tunnel begins with, in nanoseconds: section 6.1, with up to 333 ms of jitter where the kernel has it.
pub open spec fn usual_params() -> TimerParams {
    TimerParams {
        keepalive_timeout: RangeInclusive { start: 10_000_000_000, end: 10_000_000_000 },
        new_handshake_timeout: RangeInclusive { start: 15_000_000_000, end: 15_333_000_000 },
        rekey_timeout: RangeInclusive { start: 5_000_000_000, end: 5_333_000_000 },
        rekey_after_time: RangeInclusive { start: 120_000_000_000, end: 120_000_000_000 },
    }
}

/// A copy of the tuning, of a key or of a header is the same as what was copied, so that a caller may change one value of it and give it back.
pub fn copied(p: &TimerParams, r: &RangeInclusive, i: &Instant, n: &TimerName, k: &PresharedKey, h: &WgDataHeader)
    -> (c: (TimerParams, RangeInclusive, Instant, TimerName, PresharedKey, WgDataHeader))
    ensures c.0 == *p, c.1 == *r, c.2 == *i, c.3 == *n, c.4 == *k, c.5 == *h,
{
    (p.clone(), r.clone(), i.clone(), n.clone(), k.clone(), h.clone())
}

pub fn params_unset() -> (p: TimerParams)
    ensures p == usual_params(),
{
    TimerParams::default()
}

// ---- keys, packets and messages ----

pub fn shared_key(bytes: [u8; 32]) -> (r: [u8; 32])
    ensures r@ == bytes@,
{
    let k = PresharedKey::new(bytes);
    *PresharedKey::as_bytes(&k)
}

pub fn public_key<H: Host>(secret: &StaticSecret) -> (r: PublicKey)
    ensures r.0@ == public_of(secret.0@),
{
    PublicKey::from_secret::<H>(secret)
}

/// "zero padded so that its length is a multiple of 16", but not beyond the tunnel's MTU: a packet that is longer than that stays as it is.
pub fn padded(p: Packet, mtu: u16) -> (r: Packet)
    requires p@.len() <= 0xffff,
    ensures
        r@.len() >= p@.len(), r@.subrange(0, p@.len() as int) == p@, forall|i: int| p@.len() <= i < r@.len() ==> r@[i] == 0,
        r@.len() == if p@.len() % 16 == 0 || p@.len() >= mtu { p@.len() } else if up_to_16(p@.len()) <= mtu { up_to_16(p@.len()) } else { mtu as nat },
{
    let ghost p0 = p@;
    let r = pad_to_x16(p, mtu);
    assert(r@.subrange(0, p0.len() as int) =~= p0);
    r
}

/// The next multiple of 16 after `n`, or `n`.
pub open spec fn up_to_16(n: nat) -> nat { (n + 15) / 16 * 16 }

/// A new packet is empty, and says so.
pub fn packet_empty() -> (r: (Packet, usize, bool))
    ensures r.0@.len() == 0, r.1 == 0, r.2,
{
    let p = Packet::new();
    let (n, e) = (Packet::len(&p), Packet::is_empty(&p));
    (p, n, e)
}

pub fn packet_size(p: &Packet) -> (r: (usize, bool))
    ensures r.0 == p.buf@.len(), r.1 == (p.buf@.len() == 0),
{
    (Packet::len(p), Packet::is_empty(p))
}

/// "A packet with zero length" (6.5) is a tag, which has 16 octets, and nothing more.
pub fn keepalive(m: &WgData) -> (r: bool)
    ensures r == (m.encrypted_encapsulated_packet_and_tag@.len() == 16),
{
    WgData::is_keepalive(m)
}

/// The lengths of the two handshake messages (5.4.2, 5.4.3), and what they hold before they are filled.
pub fn messages_new(sender: u32, receiver: u32, ephemeral: [u8; 32]) -> (r: (WgHandshakeInit, WgHandshakeResp, usize, usize))
    ensures
        r.2 == 148 && r.3 == 92,
        r.0@ == (Initiation { sender: 0, ephemeral: zeros(32), statik: zeros(48), stamp: zeros(28), mac1: zeros(16), mac2: zeros(16) }),
        r.1@ == (Response { sender, receiver, ephemeral: ephemeral@, empty: zeros(16), mac1: zeros(16), mac2: zeros(16) }),
{
    (WgHandshakeInit::new(), WgHandshakeResp::new(sender, receiver, ephemeral), WgHandshakeInit::LEN, WgHandshakeResp::LEN)
}

// ---- the first message, before its peer is known ----

/// Whose initiation it is: the static key inside, opened as section 5.4.2 says.
pub fn whose<H: Host>(secret: &StaticSecret, public: &PublicKey, m: &WgHandshakeInit) -> (r: Result<HalfHandshake, WireGuardError>)
    ensures
        ({
            let p = open(static_key(m@.ephemeral, dh(secret@, m@.ephemeral)), nonce(0), m@.statik, static_auth(public@, m@.ephemeral));
            r is Ok == (p is Some) && (r matches Ok(h) ==> h.peer_index == m@.sender && Some(h.peer_static_public@) == p)
                && (r matches Err(e) ==> e is InvalidAeadTag)
        }),
{
    parse_handshake_anon::<H>(secret, public, m)
}

// ---- the indices ----

/// One number of the generator, as it gave it.
pub fn index_drawn<R: Rng>(rng: &mut R) -> (v: u32)
    ensures rng.rolled() == old(rng).rolled().push(v),
{
    IndexTable::next_id(rng)
}

/// A new table takes the generator as it is, and its book has `n` empty pages.
pub fn table_new<R: Rng>(rng: R, Ghost(n): Ghost<nat>) -> (r: (IndexTable<R>, Tracked<GhostSubmap<int, Seq<(nat, u32)>>>, Tracked<Receipt>))
    ensures
        r.0.id().before == rng.rolled(), r.0.id().pages == n, r.1@.id() == r.0.id().book,
        r.2@.id() == r.0.id().observation, r.2@@ == rng.rolled(),
        forall|p: int| #[trigger] r.1@@.contains_key(p) <==> 0 <= p < n, forall|p: int| 0 <= p < n ==> (#[trigger] r.1@@[p]).len() == 0,
{
    IndexTable::from_rng(rng, Ghost(n))
}

/// Two indices in hand from one table differ, and each can be given back. None of it waits for a lock that the caller has, and none of it leaves
/// the lock taken. The page has both, in order.
pub fn indices<R: Rng>(rng: R, Tracked(turn): Tracked<&mut Turn>) -> (r: (u32, u32))
    requires !old(turn).holds(),
    ensures r.0 != r.1, *turn == *old(turn),
{
    let (table, Tracked(mut pages), _) = table_new(rng, Ghost(1));
    proof { assert(pages@.contains_key(0)); assert(pages@[0].len() == 0); }
    let tracked mut page = pages.split_points_to(0);
    let mut a = IndexTable::new_index(&table, Tracked(turn), Tracked(&mut page));
    let ghost first = page.value();
    let other = IndexTable::clone(&table);
    let b = IndexTable::new_index(&other, Tracked(turn), Tracked(&mut page));
    a.differs(&b);
    let r = (Index::value(&a), Index::value(&b));
    let there = IndexTable::in_use(&table, r.0, Tracked(Some(a.token.borrow())), Tracked(turn));
    assert(there);
    assert(page.value().drop_last() == first);
    assert(page.value().len() == 2 && page.value()[0].1 == r.0 && page.value()[1].1 == r.1) by {
        assert(page.value().drop_last()[0] == page.value()[0]);
        assert(first.last() == first[0]);
    }
    a.free(Tracked(turn));
    b.free(Tracked(turn));
    r
}

/// The new index is another than any in hand, and the caller's page has it, after those that it had.
pub fn index_kept<R: Rng>(table: &IndexTable<R>, x: &mut Index<R>, Tracked(turn): Tracked<&mut Turn>, Tracked(page): Tracked<&mut Page>) -> (y: Index<R>)
    requires old(x).wf(), old(x).table.id() == table.id(), !old(turn).holds(), old(page).id() == table.id().book,
    ensures
        y.wf(), y.table.id() == table.id(), y.value != x.value, x.value == old(x).value, x.wf(), *turn == *old(turn),
        page.id() == old(page).id(), page.key() == old(page).key(), page.value() == old(page).value().push(page.value().last()), page.value().last().1 == y.value,
{
    let mut y = IndexTable::new_index(table, Tracked(turn), Tracked(page));
    y.differs(x);
    assert(page.value() =~= page.value().drop_last().push(page.value().last()));
    y
}

/// An index that somebody has is in the table.
pub fn index_there<R: Rng>(table: &IndexTable<R>, v: u32, Tracked(held): Tracked<&GhostSingleton<u32>>, Tracked(turn): Tracked<&mut Turn>) -> (r: bool)
    requires held@ == v, held.id() == table.id().used, !old(turn).holds(),
    ensures r, *turn == *old(turn),
{
    IndexTable::in_use(table, v, Tracked(Some(held)), Tracked(turn))
}

/// An attempt that is given up gives its index back.
pub fn attempt_dropped<R: Rng>(x: HandshakeState<R>, Tracked(turn): Tracked<&mut Turn>)
    requires x is InitSent ==> x->InitSent_0.local_index.wf(), !old(turn).holds(),
    ensures *turn == *old(turn),
{
    x.free(Tracked(turn));
}

} // verus!
