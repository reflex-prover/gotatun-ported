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
use vstd::prelude::*;
use crate::protocol::WireGuard::crypto::*;
use crate::protocol::WireGuard::messages::*;
use crate::protocol::WireGuard::state::{elapsed, Event};
use super::bytes::*;
use super::errors::{why, WireGuardError};
use super::host::{horizon, only_looked, Host, Rng};
use super::index_table::{drew, Index, IndexTable, Page};
use super::lock::Turn;
use super::packet::{WgCookieReply, WgHandshakeInit, WgHandshakeResp};
use super::psk::PresharedKey;
use super::session::{ReceivingKeyCounterValidator, Session};
use super::time::{Duration, Instant};
use super::x25519;

verus! {

pub(super) const LABEL_MAC1: [u8; 8] = [109, 97, 99, 49, 45, 45, 45, 45]; // [port, T4]
pub(super) const LABEL_COOKIE: [u8; 8] = [99, 111, 111, 107, 105, 101, 45, 45]; // [port, T4]
/// WireGuard represents an absent optional PSK by mixing 32 zero bytes.
// [port, T4] [port, T11]
pub(super) exec const ZERO_PRESHARED_KEY: [u8; 32]
    ensures ZERO_PRESHARED_KEY@ == zeros(32),
{
    let zero = [0u8; 32];
    assert(zero@ =~= zeros(32));
    zero
}

// initiator.chaining_key = HASH(CONSTRUCTION)
// [port, T4] [port, T14]
pub(super) const INITIAL_CHAIN_KEY: [u8; 32] = [
    96, 226, 109, 174, 243, 39, 239, 192, 46, 195, 53, 226, 160, 37, 210, 208, 22, 235, 66, 6, 248,
    114, 119, 245, 45, 56, 209, 152, 139, 120, 205, 54,
];

// initiator.chaining_hash = HASH(initiator.chaining_key || IDENTIFIER)
// [port, T4] [port, T14]
pub(super) const INITIAL_CHAIN_HASH: [u8; 32] = [
    34, 17, 179, 97, 8, 26, 197, 102, 105, 18, 67, 219, 69, 138, 213, 50, 45, 156, 108, 102, 34,
    147, 232, 183, 14, 225, 156, 101, 186, 7, 158, 243,
];

proof fn constants()
    ensures
        LABEL_MAC1@ == label_mac1(), LABEL_COOKIE@ == label_cookie(),
        INITIAL_CHAIN_KEY@ == first_chain(), INITIAL_CHAIN_HASH@ == first_hash(),
{
    assert(LABEL_MAC1@ =~= label_mac1());
    assert(LABEL_COOKIE@ =~= label_cookie());
    assert(INITIAL_CHAIN_KEY@ =~= first_chain());
    assert(INITIAL_CHAIN_HASH@ =~= first_hash());
}

// [port, T6]
fn b2s_hash<H: Host>(data1: &[u8], data2: &[u8]) -> (h: [u8; 32])
    ensures h@ == hash(data1@ + data2@),
{
    H::b2s_hash(data1, data2)
}

// [port, T6]
fn b2s_hmac<H: Host>(key: &[u8], data1: &[u8]) -> (h: [u8; 32])
    ensures h@ == hmac(key@, data1@),
{
    H::b2s_hmac(key, data1)
}

// [port, T6]
fn b2s_hmac2<H: Host>(key: &[u8], data1: &[u8], data2: &[u8]) -> (h: [u8; 32])
    ensures h@ == hmac(key@, data1@ + data2@),
{
    H::b2s_hmac2(key, data1, data2)
}

// [port, T6]
fn b2s_keyed_mac_16<H: Host>(key: &[u8], data1: &[u8]) -> (h: [u8; 16])
    ensures h@ == mac(key@, data1@),
{
    H::b2s_keyed_mac_16(key, data1)
}

// [port, T2] [port, T6]
fn aead_chacha20_seal<H: Host, const N: usize>(ciphertext: &mut [u8; N], key: &[u8; 32], counter: u64, data: &[u8], aad: &[u8])
    requires N == data@.len() + 16,
    ensures ciphertext@ == aead(key@, counter, data@, aad@),
{
    let nonce = counter_nonce(counter);
    let sealed = H::seal(key, nonce, data, aad);
    ciphertext.copy_from_slice(sealed.as_slice());
}

// [port, T2] [port, T6]
fn aead_chacha20_open<H: Host, const N: usize>(
    buffer: &mut [u8; N],
    key: &[u8; 32],
    counter: u64,
    data: &[u8],
    aad: &[u8],
) -> (r: Result<(), WireGuardError>)
    requires data@.len() == N + 16,
    ensures match open(key@, nonce(counter), data@, aad@) {
        Some(p) => r is Ok && buffer@ == p,
        None => r == Err::<(), WireGuardError>(WireGuardError::InvalidAeadTag),
    },
{
    let nonce = counter_nonce(counter);
    let plaintext = match H::open(key, nonce, data, aad) {
        Some(p) => p,
        None => return Err(WireGuardError::InvalidAeadTag),
    };
    buffer.copy_from_slice(plaintext.as_slice());
    Ok(())
}

/// This struct represents a 12 byte [`Tai64N`](https://cr.yp.to/libtai/tai64.html) timestamp
// [port, T14]
pub struct Tai64N {
    pub secs: u64,
    pub nano: u32,
}

/// This struct computes a [`Tai64N`](https://cr.yp.to/libtai/tai64.html) timestamp from current system time
// [port, T1] [port, T14]
pub struct TimeStamper {
    pub duration_at_start: Duration,
    pub instant_at_start: Instant,
}

impl TimeStamper {
    pub open spec fn wf(&self) -> bool { self.duration_at_start < horizon() }

    /// The time a stamp taken at this reading holds.
    pub open spec fn date(&self, reading: nat) -> nat { self.duration_at_start as nat + elapsed(reading, self.instant_at_start.t as nat, 0) }

    /// Create a new [`TimeStamper`]
    // [port, T1]
    pub(super) fn new<H: Host>(host: &mut H) -> (s: TimeStamper)
        ensures
            s.wf(), old(host).clock() <= s.instant_at_start.t, host.clock() == s.instant_at_start.t, host.drawn() == old(host).drawn(),
            host.dates() == old(host).dates().push(s.duration_at_start as nat), host.looks() == old(host).looks() + 1,
    {
        TimeStamper {
            duration_at_start: host.system_time(),
            instant_at_start: Instant::now(host),
        }
    }

    /// Take time reading and generate a 12 byte timestamp
    // [port, T1] [port, T2]
    pub(super) fn stamp<H: Host>(&self, host: &mut H) -> (r: [u8; 12])
        requires self.wf(),
        ensures r@ == tai64n(self.date(host.clock())), host.clock() < horizon(), only_looked(*old(host), *host, 1),
    {
        // https://git.kernel.org/pub/scm/linux/kernel/git/torvalds/linux.git/tree/drivers/net/wireguard/noise.c#n512
        const TAI64_BASE: u64 = 0x4000_0000_0000_000a;
        let mut ext_stamp = [0u8; 12];
        let stamp = Instant::now(host).duration_since(self.instant_at_start) + self.duration_at_start;
        let mut octets: Vec<u8> = Vec::new();
        push_be_u64(&mut octets, (stamp / 1_000_000_000) as u64 + TAI64_BASE);
        push_be_u32(&mut octets, (stamp % 1_000_000_000) as u32);
        proof {
            big_endian_len(tai64(stamp as nat / second()), 8);
            big_endian_len(stamp as nat % second(), 4);
            assert(octets@ =~= tai64n(stamp as nat));
        }
        ext_stamp.copy_from_slice(octets.as_slice());
        ext_stamp
    }
}

impl Tai64N {
    /// The number that the 12 octets denote.
    pub open spec fn num(&self) -> nat { self.secs as nat * 0x1_0000_0000 + self.nano as nat }

    /// A zeroed out timestamp
    // [port, T11] [port, T14]
    fn zero() -> (t: Tai64N)
        ensures t.num() == 0,
    {
        Tai64N { secs: 0, nano: 0 }
    }

    /// Parse a timestamp from a 12 byte u8 slice
    // [port, T2] [port, T6]
    fn parse(buf: &[u8; 12]) -> (r: Result<Tai64N, WireGuardError>)
        ensures r matches Ok(t) && t.num() == number(buf@),
    {
        let sec_bytes = vstd::slice::slice_subrange(buf.as_slice(), 0, 8);
        let nano_bytes = vstd::slice::slice_subrange(buf.as_slice(), 8, 12);
        let secs = from_be_bytes(sec_bytes);
        let nano = from_be_bytes(nano_bytes);
        proof {
            number_concat(sec_bytes@, nano_bytes@);
            assert(sec_bytes@ + nano_bytes@ =~= buf@);
            reveal_with_fuel(power, 9);
            assert(power(4) == 0x1_0000_0000) by (compute);
        }

        // WireGuard does not actually expect tai64n timestamp, just monotonically increasing one

        Ok(Tai64N { secs, nano: nano as u32 })
    }

    /// Check if this timestamp represents a time that is chronologically after the time represented
    /// by the other timestamp
    // [port, T11] [port, T14]
    pub(super) fn after(&self, other: &Tai64N) -> (r: bool)
        ensures r == (self.num() > other.num()),
    {
        (self.secs > other.secs) || ((self.secs == other.secs) && (self.nano > other.nano))
    }
}

/// Parameters used by the noise protocol
// [port, T6] [port, T14]
pub struct NoiseParams {
    /// Our static public key
    pub static_public: x25519::PublicKey,
    /// Our static private key
    pub static_private: x25519::StaticSecret,
    /// Static public key of the other party
    pub peer_static_public: x25519::PublicKey,
    /// A shared key = DH(`static_private`, `peer_static_public`)
    pub static_shared: x25519::SharedSecret,
    /// A pre-computation of HASH("mac1----", `peer_static_public`) for this peer
    pub sending_mac1_key: [u8; 32],
    /// An optional preshared key
    pub preshared_key: Option<PresharedKey>,
}

// [port, T1] [port, T6] [port, T14]
pub struct HandshakeInitSentState<R: Rng> {
    pub local_index: Index<R>,
    pub hash: [u8; 32],
    pub chaining_key: [u8; 32],
    pub ephemeral_private: x25519::ReusableSecret,
    pub time_sent: Instant,
}

// [port, T6] [port, T14]
pub enum HandshakeState<R: Rng> {
    /// No handshake in process
    None,
    /// We initiated the handshake
    InitSent(HandshakeInitSentState<R>),
    /// Handshake initiated by peer
    InitReceived {
        hash: [u8; 32],
        chaining_key: [u8; 32],
        peer_ephemeral_public: x25519::PublicKey,
        peer_index: u32,
    },
    /// Handshake was established too long ago (implies no handshake is in progress)
    Expired,
}

impl<R: Rng> HandshakeState<R> {
    /// The initiation it waits for the answer of, by our index.
    pub open spec fn sent(&self) -> Option<(u32, Pending)> {
        match self {
            HandshakeState::InitSent(s) => Some((s.local_index.value,
                Pending { secret: s.ephemeral_private@, at: Transcript { hash: s.hash@, chain: s.chaining_key@ } })),
            _ => None,
        }
    }

    /// The attempt, if it is one, was sent between `from` and `to`.
    pub open spec fn sent_between(&self, from: nat, to: nat) -> bool { self matches HandshakeState::InitSent(s) ==> from <= s.time_sent.t <= to }

    pub open spec fn wf(&self, table: IndexTable<R>) -> bool {
        &&& !(self is InitReceived)
        &&& self matches HandshakeState::InitSent(s) ==> s.local_index.wf() && s.local_index.table.id() == table.id()
    }

    /// Upstream's `Drop` of the index.
    // [port, T7]
    pub(super) fn free(self, Tracked(turn): Tracked<&mut Turn>)
        requires self matches HandshakeState::InitSent(s) ==> s.local_index.wf(), !old(turn).holds(),
        ensures *turn == *old(turn),
    {
        if let HandshakeState::InitSent(s) = self {
            s.local_index.free(Tracked(turn));
        }
    }
}

/// WireGuard handshake state machine.
///
/// Manages the Noise protocol handshake for establishing secure sessions.
// [port, T6] [port, T14]
pub struct Handshake<R: Rng> {
    pub params: NoiseParams,
    /// Shared table for session indices.
    pub index_table: IndexTable<R>,
    /// Allow to have two outgoing handshakes in flight, because sometimes we may receive a delayed
    /// response to a handshake with bad networks
    pub previous: HandshakeState<R>,
    /// Current handshake state
    pub state: HandshakeState<R>,
    pub cookies: Cookies,
    /// The timestamp of the last handshake we received
    pub last_handshake_timestamp: Tai64N,
    // TODO: make TimeStamper a singleton
    pub stamper: TimeStamper,
    pub last_rtt: Option<u32>,
}

/// How long the answer took to a message sent at `sent`, in milliseconds, if it is there at `now`. (32 bits have room for 49 days.)
pub open spec fn round_trip(sent: nat, now: nat) -> u32 { (elapsed(now, sent, 0) / 1_000_000 % 0x1_0000_0000) as u32 }

pub proof fn none_new<R: Rng>(a: Handshake<R>, b: Handshake<R>, now: nat)
    requires b.state == a.state, b.previous == a.previous,
    ensures b.tried(a, now, seq![]),
{
}

/// What was timely stays so as the clock goes on.
pub proof fn still_timely<R: Rng>(a: Handshake<R>, b: Handshake<R>, n: nat, m: nat)
    requires
        a.timely(n), n <= m, b.state == a.state, b.previous == a.previous, b.last_rtt == a.last_rtt,
        b.stamper.instant_at_start == a.stamper.instant_at_start,
    ensures b.timely(m),
{
}

proof fn round_trip_fits(sent: nat, now: nat)
    requires sent <= now,
    ensures round_trip(sent, now) * 1_000_000 <= now - sent,
{
}

// [port, T14]
pub struct Cookies {
    pub last_mac1: Option<[u8; 16]>,
    pub index: u32,
    pub write_cookie: Option<[u8; 16]>,
}

impl Cookies {
    pub open spec fn asked(&self) -> Option<(u32, Bytes)> { match self.last_mac1 { Some(m) => Some((self.index, m@)), None => None } }
    pub open spec fn cookie(&self) -> Option<Bytes> { match self.write_cookie { Some(c) => Some(c@), None => None } }
}

/// Partial handshake information extracted from a handshake initiation packet.
///
/// This contains the peer's index and public key without requiring knowledge
/// of which peer sent the packet.
// [port, T14]
pub struct HalfHandshake {
    /// The sender's session index.
    pub peer_index: u32,
    /// The sender's static public key.
    pub peer_static_public: [u8; 32],
}

/// Parse a handshake initiation packet without prior knowledge of the sender.
///
/// This performs cryptographic validation to extract the peer's public key
/// from the handshake initiation, allowing the receiver to identify the peer.
///
/// # Errors
///
/// Returns an error if the packet is malformed or cryptographic validation fails.
// [port, T2] [port, T6]
pub fn parse_handshake_anon<H: Host>(
    static_private: &x25519::StaticSecret,
    static_public: &x25519::PublicKey,
    packet: &WgHandshakeInit,
) -> (r: Result<HalfHandshake, WireGuardError>)
    ensures match open(static_key(packet@.ephemeral, dh(static_private@, packet@.ephemeral)), nonce(0), packet@.statik, static_auth(static_public@, packet@.ephemeral)) {
        Some(p) => r matches Ok(h) && h.peer_index == packet@.sender && h.peer_static_public@ == p,
        None => r == Err::<HalfHandshake, WireGuardError>(WireGuardError::InvalidAeadTag),
    },
{
    proof { constants(); one_octet(); }
    let peer_index = packet.sender_idx;
    // initiator.chaining_key = HASH(CONSTRUCTION)
    let mut chaining_key = INITIAL_CHAIN_KEY;
    // initiator.hash = HASH(HASH(initiator.chaining_key || IDENTIFIER) || responder.static_public)
    let mut hash = INITIAL_CHAIN_HASH;
    hash = b2s_hash::<H>(&hash, static_public.as_bytes());
    // msg.unencrypted_ephemeral = DH_PUBKEY(initiator.ephemeral_private)
    let peer_ephemeral_public = x25519::PublicKey(packet.unencrypted_ephemeral);
    // initiator.hash = HASH(initiator.hash || msg.unencrypted_ephemeral)
    hash = b2s_hash::<H>(&hash, peer_ephemeral_public.as_bytes());
    proof { kdf_is(chaining_key@, peer_ephemeral_public@); }
    // temp = HMAC(initiator.chaining_key, msg.unencrypted_ephemeral)
    // initiator.chaining_key = HMAC(temp, 0x1)
    chaining_key = b2s_hmac::<H>(
        &b2s_hmac::<H>(&chaining_key, peer_ephemeral_public.as_bytes()),
        &[0x01],
    );
    // temp = HMAC(initiator.chaining_key, DH(initiator.ephemeral_private, responder.static_public))
    let ephemeral_shared = static_private.diffie_hellman::<H>(&peer_ephemeral_public);
    proof { kdf_is(chaining_key@, ephemeral_shared@); }
    let temp = b2s_hmac::<H>(&chaining_key, ephemeral_shared.as_bytes());
    // initiator.chaining_key = HMAC(temp, 0x1)
    chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
    // key = HMAC(temp, initiator.chaining_key || 0x2)
    let key = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);

    let mut peer_static_public = [0u8; 32];
    // msg.encrypted_static = AEAD(key, 0, initiator.static_public, initiator.hash)
    aead_chacha20_open::<H, 32>(
        &mut peer_static_public,
        &key,
        0,
        &packet.encrypted_static,
        &hash,
    )?;

    Ok(HalfHandshake {
        peer_index,
        peer_static_public,
    })
}

impl NoiseParams {
    pub open spec fn id(&self) -> Identity {
        Identity {
            secret: self.static_private@, public: self.static_public@, peer: self.peer_static_public@,
            psk: match self.preshared_key { Some(k) => k@, None => zeros(32) },
        }
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.static_public@ == public_of(self.static_private@)
        &&& self.static_shared@ == dh(self.static_private@, self.peer_static_public@)
        &&& self.sending_mac1_key@ == hash(label_mac1() + self.peer_static_public@)
    }

    /// New noise params struct from our secret key, peers public key, and optional preshared key
    // [port, T6]
    fn new<H: Host>(
        static_private: x25519::StaticSecret,
        static_public: x25519::PublicKey,
        peer_static_public: x25519::PublicKey,
        preshared_key: Option<PresharedKey>,
    ) -> (p: NoiseParams)
        requires static_public@ == public_of(static_private@),
        ensures
            p.wf(), p.preshared_key == preshared_key, p.id() == (Identity {
                secret: static_private@, public: static_public@, peer: peer_static_public@,
                psk: match preshared_key { Some(k) => k@, None => zeros(32) },
            }),
    {
        proof { constants(); }
        let static_shared = static_private.diffie_hellman::<H>(&peer_static_public);

        let initial_sending_mac_key = b2s_hash::<H>(&LABEL_MAC1, peer_static_public.as_bytes());

        NoiseParams {
            static_public,
            static_private,
            peer_static_public,
            static_shared,
            sending_mac1_key: initial_sending_mac_key,
            preshared_key,
        }
    }

    /// Set a new private key
    // the assertion that the keys belong together is a precondition
    // [port, T10]
    fn set_static_private<H: Host>(
        &mut self,
        static_private: x25519::StaticSecret,
        static_public: x25519::PublicKey,
    )
        requires old(self).wf(), static_public@ == public_of(static_private@),
        ensures self.wf(), self.preshared_key == old(self).preshared_key, self.id() == (Identity { secret: static_private@, public: static_public@, ..old(self).id() }),
    {
        self.static_private = static_private;
        self.static_public = static_public;

        self.static_shared = self.static_private.diffie_hellman::<H>(&self.peer_static_public);
    }

    // [port, T11] [port, T14]
    fn set_preshared_key(&mut self, preshared_key: Option<PresharedKey>)
        requires old(self).wf(),
        ensures self.wf(), self.preshared_key == preshared_key, self.id() == (Identity { psk: self.id().psk, ..old(self).id() }),
    {
        self.preshared_key = preshared_key;
    }

    // [port, T11] [port, T14]
    fn preshared_key(&self) -> (k: Option<&PresharedKey>)
        ensures match k { Some(k) => self.preshared_key == Some(*k), None => self.preshared_key is None },
    {
        self.preshared_key.as_ref()
    }

    // [port, T3]
    fn preshared_key_bytes(&self) -> (k: [u8; 32])
        ensures k@ == self.id().psk,
    {
        match &self.preshared_key {
            Some(k) => *k.as_bytes(),
            None => ZERO_PRESHARED_KEY,
        }
    }
}

/// Between `a` and `b` no attempt was sent.
pub proof fn tried_then<R: Rng>(a: Handshake<R>, b: Handshake<R>, c: Handshake<R>, now: nat, prefix: Seq<Event>, es: Seq<Event>)
    requires
        b.state == a.state, b.previous == a.previous, c.tried(b, now, es),
        prefix.len() == 0 || !(prefix.last() is Initiate),
    ensures c.tried(a, now, prefix + es),
{
    if es.len() > 0 { assert((prefix + es).last() == es.last()); }
    else { assert(prefix + es =~= prefix); }
}

impl<R: Rng> Handshake<R> {
    pub open spec fn id(&self) -> Identity { self.params.id() }
    pub open spec fn latest(&self) -> nat { self.last_handshake_timestamp.num() }

    /// When the attempts were sent and how long the last answer took is between the making of the tunnel and `now`.
    pub open spec fn timely(&self, now: nat) -> bool {
        let first = self.stamper.instant_at_start.t;
        &&& first <= now && self.state.sent_between(first as nat, now) && self.previous.sent_between(first as nat, now)
        &&& self.last_rtt matches Some(ms) ==> ms * 1_000_000 <= now - first
    }

    /// Initiation ends a sending call. The stamp reading in that event can precede
    /// the send reading `now`. Rotation keeps the entire old attempt, including its time.
    pub open spec fn tried(&self, old: Handshake<R>, now: nat, es: Seq<Event>) -> bool {
        if es.len() > 0 && es.last() is Initiate {
            let i = es.last()->Initiate_index;
            &&& self.state is InitSent && self.state->InitSent_0.local_index.value == i && old.apart(i)
            &&& self.state->InitSent_0.time_sent.t == now
            &&& self.previous == old.state
        } else {
            &&& self.state is InitSent ==> self.state == old.state
            &&& self.previous is InitSent ==> self.previous == old.previous || self.previous == old.state
        }
    }

    /// When the attempt with index `i` was sent.
    pub open spec fn sent_at(&self, i: u32) -> nat {
        if self.trying() == Some(i) { self.state->InitSent_0.time_sent.t as nat } else { self.previous->InitSent_0.time_sent.t as nat }
    }

    /// The initiations that a response may still answer.
    pub open spec fn pending(&self) -> Map<u32, Pending> {
        let older = match self.previous.sent() { Some((i, p)) => Map::<u32, Pending>::empty().insert(i, p), None => Map::empty() };
        match self.state.sent() { Some((i, p)) => older.insert(i, p), None => older }
    }

    pub open spec fn trying(&self) -> Option<u32> { match self.state.sent() { Some((i, _)) => Some(i), None => None } }

    pub open spec fn wf(&self) -> bool {
        &&& self.params.wf() && self.stamper.wf()
        &&& self.state.wf(self.index_table) && self.previous.wf(self.index_table) && (self.cookies.last_mac1 is None ==> self.cookies.index == 0)
        &&& self.state.sent() matches Some((i, _)) ==> (self.previous.sent() matches Some((j, _)) ==> i != j)
    }

    /// Everything but the handshakes in flight, the timestamp of the peer and the cookies.
    pub open spec fn same_party(&self, old: Handshake<R>) -> bool {
        self.params == old.params && self.index_table == old.index_table && self.stamper == old.stamper
    }

    // [port, T5]
    pub(super) fn new<H: Host>(
        static_private: x25519::StaticSecret,
        static_public: x25519::PublicKey,
        peer_static_public: x25519::PublicKey,
        index_table: IndexTable<R>,
        preshared_key: Option<PresharedKey>,
        host: &mut H,
    ) -> (h: Handshake<R>)
        requires static_public@ == public_of(static_private@),
        ensures
            h.wf(), h.id() == (Identity {
                secret: static_private@, public: static_public@, peer: peer_static_public@,
                psk: match preshared_key { Some(k) => k@, None => zeros(32) },
            }),
            h.last_rtt is None, h.state is None, h.previous is None, h.latest() == 0, h.cookies.asked() is None, h.cookies.cookie() is None, h.index_table == index_table,
            old(host).clock() <= h.stamper.instant_at_start.t, host.clock() == h.stamper.instant_at_start.t, host.drawn() == old(host).drawn(),
            host.dates() == old(host).dates().push(h.stamper.duration_at_start as nat), host.looks() == old(host).looks() + 1,
            h.params.preshared_key == preshared_key,
    {
        let params = NoiseParams::new::<H>(
            static_private,
            static_public,
            peer_static_public,
            preshared_key,
        );

        Handshake {
            params,
            index_table,
            previous: HandshakeState::None,
            state: HandshakeState::None,
            last_handshake_timestamp: Tai64N::zero(),
            stamper: TimeStamper::new(host),
            cookies: Cookies { last_mac1: None, index: 0, write_cookie: None },
            last_rtt: None,
        }
    }

    // [port, T11] [port, T14]
    pub(super) fn is_in_progress(&self) -> (b: bool)
        requires self.wf(),
        ensures b == (self.trying() is Some),
    {
        !matches!(self.state, HandshakeState::None | HandshakeState::Expired)
    }

    // [port, T11] [port, T14]
    pub(super) fn timer(&self) -> (t: Option<Instant>)
        ensures t is Some == (self.trying() is Some),
    {
        match self.state {
            HandshakeState::InitSent(HandshakeInitSentState { time_sent, .. }) => Some(time_sent),
            _ => None,
        }
    }

    // [port, T7]
    pub(super) fn set_expired(&mut self, Tracked(turn): Tracked<&mut Turn>)
        requires old(self).wf(), !old(turn).holds(),
        ensures
            *turn == *old(turn),
            self.wf(), self.state is Expired, self.previous is Expired, self.same_party(*old(self)), self.cookies == old(self).cookies,
            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,
    {
        replace(&mut self.previous, HandshakeState::Expired).free(Tracked(turn));
        replace(&mut self.state, HandshakeState::Expired).free(Tracked(turn));
    }

    /// Reset the handshake to its initial state, so a fresh handshake can be initiated.
    // [port, T7]
    pub(super) fn reset(&mut self, Tracked(turn): Tracked<&mut Turn>)
        requires old(self).wf(), !old(turn).holds(),
        ensures
            *turn == *old(turn),
            self.wf(), self.state is None, self.previous is None, self.same_party(*old(self)), self.cookies == old(self).cookies,
            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,
    {
        replace(&mut self.previous, HandshakeState::None).free(Tracked(turn));
        replace(&mut self.state, HandshakeState::None).free(Tracked(turn));
    }

    // [port, T11] [port, T14]
    pub(super) fn is_expired(&self) -> (b: bool)
        ensures b == (self.state is Expired),
    {
        matches!(self.state, HandshakeState::Expired)
    }

    // [port, T11] [port, T14]
    pub(super) fn has_cookie(&self) -> (b: bool)
        ensures b == (self.cookies.cookie() is Some),
    {
        self.cookies.write_cookie.is_some()
    }

    // [port, T11] [port, T14]
    pub(super) fn clear_cookie(&mut self)
        ensures
            self.cookies == (Cookies { write_cookie: None, ..old(self).cookies }), self.same_party(*old(self)),
            self.state == old(self).state, self.previous == old(self).previous, self.last_handshake_timestamp == old(self).last_handshake_timestamp,
            self.last_rtt == old(self).last_rtt,
    {
        self.cookies.write_cookie = None;
    }

    // [port, T7]
    pub(super) fn set_static_private<H: Host>(
        &mut self,
        private_key: x25519::StaticSecret,
        public_key: x25519::PublicKey,
        Tracked(turn): Tracked<&mut Turn>,
    )
        requires old(self).wf(), public_key@ == public_of(private_key@), !old(turn).holds(),
        ensures
            *turn == *old(turn),
            self.wf(), self.id() == (Identity { secret: private_key@, public: public_key@, ..old(self).id() }), self.state is None, self.previous is None,
            self.index_table == old(self).index_table, self.stamper == old(self).stamper, self.cookies == old(self).cookies,
            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.params.preshared_key == old(self).params.preshared_key,
            self.last_rtt == old(self).last_rtt,
    {
        self.params.set_static_private::<H>(private_key, public_key);
        // Invalidate in-flight handshakes
        replace(&mut self.state, HandshakeState::None).free(Tracked(turn));
        replace(&mut self.previous, HandshakeState::None).free(Tracked(turn));
    }

    /// Set or clear the preshared key used by future handshakes.
    ///
    /// This update does not invalidate already-established transport sessions, but future
    /// handshakes will fail unless the remote peer is updated with the same preshared key.
    // [port, T11] [port, T14]
    pub(super) fn set_preshared_key(&mut self, preshared_key: Option<PresharedKey>)
        requires old(self).wf(),
        ensures
            self.wf(), self.params.preshared_key == preshared_key, self.id() == (Identity { psk: self.id().psk, ..old(self).id() }),
            self.state == old(self).state, self.previous == old(self).previous, self.index_table == old(self).index_table,
            self.stamper == old(self).stamper, self.cookies == old(self).cookies, self.last_handshake_timestamp == old(self).last_handshake_timestamp,
            self.last_rtt == old(self).last_rtt,
    {
        self.params.set_preshared_key(preshared_key);
    }

    /// Get the configured preshared key.
    // [port, T11] [port, T14]
    pub(super) fn preshared_key(&self) -> (k: Option<&PresharedKey>)
        ensures match k { Some(k) => self.params.preshared_key == Some(*k), None => self.params.preshared_key is None },
    {
        self.params.preshared_key()
    }

    /// Our index `i` is none of those in flight.
    pub open spec fn apart(&self, i: u32) -> bool {
        &&& self.state.sent() matches Some((j, _)) ==> i != j
        &&& self.previous.sent() matches Some((j, _)) ==> i != j
    }

    /// An index in hand is none of those in flight.
    // [port, T11]
    pub(super) fn differs(&self, index: &mut Index<R>)
        requires self.wf(), old(index).wf(), old(index).table.id() == self.index_table.id(),
        ensures index.wf(), *index == *old(index), self.apart(index.value),
    {
        if let HandshakeState::InitSent(s) = &self.state { index.differs(&s.local_index); }
        if let HandshakeState::InitSent(s) = &self.previous { index.differs(&s.local_index); }
    }

    /// What answering `m` leaves.
    pub open spec fn answered(&self, old: Handshake<R>, m: Initiation, resp: WgHandshakeResp, session: Session<R>, secret: Bytes) -> bool {
        &&& self.wf() && self.same_party(old) && self.state is None && self.previous == old.state && self.last_rtt == old.last_rtt
        &&& judge_initiation(old.id(), old.latest(), m) == Ok::<nat, Why>(self.latest())
        &&& resp@ == response(old.id(), m, resp.sender_idx, secret, old.cookies.cookie())
        &&& self.cookies.cookie() == old.cookies.cookie() && self.cookies.asked() == Some((resp.sender_idx, resp.mac1@))
        &&& session.receiving_index.wf() && session.receiving_index.table.id() == self.index_table.id()
        &&& session.receiving_index.value == resp.sender_idx && self.apart(resp.sender_idx)
        &&& session.sending_index == m.sender && (session.receiver@, session.sender@) == responder_keys(old.id(), m, secret)
        &&& session.sending_key_counter == 0 && session.receiving_key_counter.is(Set::empty(), 0)
    }

    // [port, T1] [port, T2] [port, T7]
    #[verifier::spinoff_prover]
    pub(super) fn receive_handshake_initialization<H: Host>(
        &mut self,
        packet: WgHandshakeInit,
        host: &mut H,
        Tracked(turn): Tracked<&mut Turn>,
        Tracked(page): Tracked<&mut Page>,
    ) -> (r: Result<(WgHandshakeResp, Session<R>), WireGuardError>)
        requires old(self).wf(), !old(turn).holds(), old(page).id() == old(self).index_table.id().book,
        ensures
            *turn == *old(turn),
            old(host).clock() == host.clock(), old(host).looks() == host.looks(), old(host).dates() == host.dates(),
            match judge_initiation(old(self).id(), old(self).latest(), packet@) {
                Ok(_) => r matches Ok((resp, session)) && host.drawn() == old(host).drawn().push(host.drawn().last())
                    && self.answered(*old(self), packet@, resp, session, host.drawn().last()) && drew(*old(page), *page, resp.sender_idx),
                Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self) && host.drawn() == old(host).drawn() && *page == *old(page),
            },
    {
        proof { constants(); one_octet(); }
        // initiator.chaining_key = HASH(CONSTRUCTION)
        let mut chaining_key = INITIAL_CHAIN_KEY;
        // initiator.hash = HASH(HASH(initiator.chaining_key || IDENTIFIER) || responder.static_public)
        let mut hash = INITIAL_CHAIN_HASH;
        hash = b2s_hash::<H>(&hash, self.params.static_public.as_bytes());
        // msg.sender_index = little_endian(initiator.sender_index)
        let peer_index = packet.sender_idx;
        // msg.unencrypted_ephemeral = DH_PUBKEY(initiator.ephemeral_private)
        let peer_ephemeral_public = x25519::PublicKey(packet.unencrypted_ephemeral);
        // initiator.hash = HASH(initiator.hash || msg.unencrypted_ephemeral)
        hash = b2s_hash::<H>(&hash, peer_ephemeral_public.as_bytes());
        proof { kdf_is(chaining_key@, peer_ephemeral_public@); }
        // temp = HMAC(initiator.chaining_key, msg.unencrypted_ephemeral)
        // initiator.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(
            &b2s_hmac::<H>(&chaining_key, peer_ephemeral_public.as_bytes()),
            &[0x01],
        );
        // temp = HMAC(initiator.chaining_key, DH(initiator.ephemeral_private, responder.static_public))
        let ephemeral_shared = self
            .params
            .static_private
            .diffie_hellman::<H>(&peer_ephemeral_public);
        proof { kdf_is(chaining_key@, ephemeral_shared@); }
        let temp = b2s_hmac::<H>(&chaining_key, ephemeral_shared.as_bytes());
        // initiator.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // key = HMAC(temp, initiator.chaining_key || 0x2)
        let key = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);

        let mut peer_static_public_decrypted = [0u8; 32];
        // msg.encrypted_static = AEAD(key, 0, initiator.static_public, initiator.hash)
        aead_chacha20_open::<H, 32>(
            &mut peer_static_public_decrypted,
            &key,
            0,
            &packet.encrypted_static,
            &hash,
        )?;

        if !constant_time_eq_n(
            self.params.peer_static_public.as_bytes(),
            &peer_static_public_decrypted,
        ) {
            return Err(WireGuardError::WrongKey);
        }

        // initiator.hash = HASH(initiator.hash || msg.encrypted_static)
        hash = b2s_hash::<H>(&hash, &packet.encrypted_static);
        proof { kdf_is(chaining_key@, self.params.static_shared@); }
        // temp = HMAC(initiator.chaining_key, DH(initiator.static_private, responder.static_public))
        let temp = b2s_hmac::<H>(&chaining_key, self.params.static_shared.as_bytes());
        // initiator.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // key = HMAC(temp, initiator.chaining_key || 0x2)
        let key = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);
        // msg.encrypted_timestamp = AEAD(key, 0, TAI64N(), initiator.hash)
        let mut timestamp = [0u8; 12];
        aead_chacha20_open::<H, 12>(&mut timestamp, &key, 0, &packet.timestamp, &hash)?;

        let timestamp = Tai64N::parse(&timestamp)?;
        if !timestamp.after(&self.last_handshake_timestamp) {
            // Possibly a replay
            return Err(WireGuardError::WrongTai64nTimestamp);
        }
        self.last_handshake_timestamp = timestamp;

        // initiator.hash = HASH(initiator.hash || msg.encrypted_timestamp)
        hash = b2s_hash::<H>(&hash, &packet.timestamp);
        proof {
            let t = responded(self.id(), packet@);
            assert(hash@ == t.hash && chaining_key@ == t.chain);
        }

        let state = replace(
            &mut self.state,
            HandshakeState::InitReceived {
                chaining_key,
                hash,
                peer_ephemeral_public,
                peer_index,
            },
        );
        replace(&mut self.previous, state).free(Tracked(turn));

        Ok(self.format_handshake_response(host, Ghost(packet@), Tracked(turn), Tracked(page)))
    }

    // [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9]
    #[verifier::spinoff_prover]
    pub(super) fn receive_handshake_response<H: Host>(
        &mut self,
        packet: &WgHandshakeResp,
        host: &mut H,
    ) -> (r: Result<Session<R>, WireGuardError>)
        requires old(self).wf(),
        ensures
            only_looked(*old(host), *host, 1),
            if !old(self).pending().contains_key(packet@.receiver) { r == Err::<Session<R>, WireGuardError>(WireGuardError::UnexpectedPacket) && *self == *old(self) } else {
                match judge_response(old(self).id(), old(self).pending()[packet@.receiver], packet@) {
                    Ok(_) => r matches Ok(session) && self.completed(*old(self), packet@, session)
                        && self.last_rtt == Some(round_trip(old(self).sent_at(packet@.receiver), host.clock()))
                        && (old(self).timely(old(host).clock()) ==> self.timely(host.clock())),
                    Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),
                }
            },
    {
        proof { constants(); one_octet(); }
        // Check if there is a handshake awaiting a response and take the correct one
        let state = match (&self.state, &self.previous) {
            (HandshakeState::InitSent(s), _) if s.local_index.value() == packet.receiver_idx => s,
            (_, HandshakeState::InitSent(s)) if s.local_index.value() == packet.receiver_idx => s,
            _ => return Err(WireGuardError::UnexpectedPacket),
        };
        let ghost p = self.pending()[packet@.receiver];
        assert(p == Pending { secret: state.ephemeral_private@, at: Transcript { hash: state.hash@, chain: state.chaining_key@ } });

        let sender_index = packet.sender_idx;

        let unencrypted_ephemeral = x25519::PublicKey(packet.unencrypted_ephemeral);
        // msg.unencrypted_ephemeral = DH_PUBKEY(responder.ephemeral_private)
        // responder.hash = HASH(responder.hash || msg.unencrypted_ephemeral)
        let mut hash = b2s_hash::<H>(&state.hash, unencrypted_ephemeral.as_bytes());
        proof { kdf_is(p.at.chain, unencrypted_ephemeral@); }
        // temp = HMAC(responder.chaining_key, msg.unencrypted_ephemeral)
        let temp = b2s_hmac::<H>(&state.chaining_key, unencrypted_ephemeral.as_bytes());
        // responder.chaining_key = HMAC(temp, 0x1)
        let mut chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // temp = HMAC(responder.chaining_key, DH(responder.ephemeral_private, initiator.ephemeral_public))
        let ephemeral_shared = state
            .ephemeral_private
            .diffie_hellman::<H>(&unencrypted_ephemeral);
        proof { kdf_is(chaining_key@, ephemeral_shared@); }
        let temp = b2s_hmac::<H>(&chaining_key, ephemeral_shared.as_bytes());
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // temp = HMAC(responder.chaining_key, DH(responder.ephemeral_private, initiator.static_public))
        proof { kdf_is(chaining_key@, dh(self.params.static_private@, unencrypted_ephemeral@)); }
        let temp = b2s_hmac::<H>(
            &chaining_key,
            self
                .params
                .static_private
                .diffie_hellman::<H>(&unencrypted_ephemeral)
                .as_bytes(),
        );
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        proof { kdf_is(chaining_key@, self.id().psk); }
        // temp = HMAC(responder.chaining_key, preshared_key)
        let temp = b2s_hmac::<H>(&chaining_key, &self.params.preshared_key_bytes());
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // temp2 = HMAC(temp, responder.chaining_key || 0x2)
        let temp2 = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);
        // key = HMAC(temp, temp2 || 0x3)
        let key = b2s_hmac2::<H>(&temp, &temp2, &[0x03]);
        // responder.hash = HASH(responder.hash || temp2)
        hash = b2s_hash::<H>(&hash, &temp2);
        // msg.encrypted_nothing = AEAD(key, 0, [empty], responder.hash)
        aead_chacha20_open::<H, 0>(&mut [], &key, 0, &packet.encrypted_nothing, &hash)?;

        // Derive keys
        // temp1 = HMAC(initiator.chaining_key, [empty])
        // temp2 = HMAC(temp1, 0x1)
        // temp3 = HMAC(temp1, temp2 || 0x2)
        // initiator.sending_key = temp2
        // initiator.receiving_key = temp3
        // initiator.sending_key_counter = 0
        // initiator.receiving_key_counter = 0
        proof { kdf_is(chaining_key@, seq![]); }
        let temp1 = b2s_hmac::<H>(&chaining_key, &no_aad());
        let temp2 = b2s_hmac::<H>(&temp1, &[0x01]);
        let temp3 = b2s_hmac2::<H>(&temp1, &temp2, &[0x02]);

        let rtt_time = Instant::now(host).duration_since(state.time_sent);
        proof { if state.time_sent.t <= host.clock() { round_trip_fits(state.time_sent.t as nat, host.clock()); } }
        self.last_rtt = Some((rtt_time / 1_000_000 % 0x1_0000_0000) as u32);

        // Remove handshake state at the very end so it's kept in case of an error
        let is_current = match &self.state {
            HandshakeState::InitSent(state) => state.local_index.value() == packet.receiver_idx,
            _ => false,
        };
        let taken = if is_current {
            replace(&mut self.state, HandshakeState::None)
        } else {
            replace(&mut self.previous, HandshakeState::None)
        };
        let HandshakeState::InitSent(state) = taken else {
            return Err(WireGuardError::UnexpectedPacket);
        };

        Ok(Session::new(
            state.local_index,
            sender_index,
            temp3,
            temp2,
        ))
    }

    /// What taking the response `m` leaves.
    pub open spec fn completed(&self, old: Handshake<R>, m: Response, session: Session<R>) -> bool {
        let i = m.receiver;
        &&& self.wf() && self.same_party(old) && self.cookies == old.cookies && self.last_handshake_timestamp == old.last_handshake_timestamp
        &&& if old.trying() == Some(i) { self.state is None && self.previous == old.previous } else { self.previous is None && self.state == old.state }
        &&& session.receiving_index.wf() && session.receiving_index.table.id() == self.index_table.id() && session.receiving_index.value == i
        &&& session.sending_index == m.sender && (session.receiver@, session.sender@) == initiator_keys(old.id(), old.pending()[i], m)
        &&& session.sending_key_counter == 0 && session.receiving_key_counter.is(Set::empty(), 0)
    }

    // [port, T2] [port, T5] [port, T6]
    pub(super) fn receive_cookie_reply<H: Host>(
        &mut self,
        packet: &WgCookieReply,
    ) -> (r: Result<(), WireGuardError>)
        requires old(self).wf(),
        ensures
            self.wf(), self.same_party(*old(self)), self.state == old(self).state, self.previous == old(self).previous,
            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.cookies.asked() == old(self).cookies.asked(), self.last_rtt == old(self).last_rtt,
            match judge_cookie(old(self).id(), old(self).cookies.asked(), packet@) {
                Ok(c) => r is Ok && self.cookies.cookie() == Some(c),
                Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),
            },
    {
        proof { constants(); }
        let mac1 = match self.cookies.last_mac1 {
            Some(mac) => mac,
            None => {
                return Err(WireGuardError::UnexpectedPacket);
            }
        };

        let local_index = self.cookies.index;
        if packet.receiver_idx != local_index {
            return Err(WireGuardError::WrongIndex);
        }
        // msg.encrypted_cookie = XAEAD(HASH(LABEL_COOKIE || responder.static_public), msg.nonce, cookie, last_received_msg.mac1)
        let key = b2s_hash::<H>(&LABEL_COOKIE, self.params.peer_static_public.as_bytes()); // TODO: pre-compute

        let plaintext = match H::xopen(&key, &packet.nonce, &packet.encrypted_cookie, &mac1) {
            Some(p) => p,
            None => return Err(WireGuardError::InvalidAeadTag),
        };

        if plaintext.len() != 16 {
            return Err(WireGuardError::InvalidPacket);
        }
        let mut cookie = [0u8; 16];
        cookie.copy_from_slice(plaintext.as_slice());
        self.cookies.write_cookie = Some(cookie);
        Ok(())
    }

    // Compute and append mac1 and mac2 to a handshake message
    // one function for each message type
    // [port, T2] [port, T5]
    fn init_mac1_and_mac2<H: Host>(&mut self, packet: &mut WgHandshakeInit, local_index: u32)
        requires old(self).params.wf(),
        ensures
            packet@ == with_macs_first(Initiation { mac1: seq![], mac2: seq![], ..old(packet)@ }, old(self).id().peer, old(self).cookies.cookie()),
            packet.sender_idx == old(packet).sender_idx,
            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((local_index, packet.mac1@)), self.same_party(*old(self)),
            self.state == old(self).state, self.previous == old(self).previous, self.last_handshake_timestamp == old(self).last_handshake_timestamp,
            self.last_rtt == old(self).last_rtt,
    {
        // msg.mac1 = MAC(HASH(LABEL_MAC1 || responder.static_public), msg[0:offsetof(msg.mac1)])
        packet.mac1 = b2s_keyed_mac_16::<H>(&self.params.sending_mac1_key, packet.until_mac1().as_slice());

        //msg.mac2 = MAC(initiator.last_received_cookie, msg[0:offsetof(msg.mac2)])
        packet.mac2 = if let Some(cookie) = &self.cookies.write_cookie {
            b2s_keyed_mac_16::<H>(cookie, packet.until_mac2().as_slice())
        } else {
            [0u8; 16]
        };
        proof { if self.cookies.write_cookie is None { zeros_are(packet.mac2@); } }

        self.cookies.index = local_index;
        self.cookies.last_mac1 = Some(packet.mac1);
    }

    // [port, T2] [port, T5]
    fn init_mac1_and_mac2_resp<H: Host>(&mut self, packet: &mut WgHandshakeResp, local_index: u32)
        requires old(self).params.wf(),
        ensures
            packet@ == with_macs_second(Response { mac1: seq![], mac2: seq![], ..old(packet)@ }, old(self).id().peer, old(self).cookies.cookie()),
            packet.sender_idx == old(packet).sender_idx,
            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((local_index, packet.mac1@)), self.same_party(*old(self)),
            self.state == old(self).state, self.previous == old(self).previous, self.last_handshake_timestamp == old(self).last_handshake_timestamp,
            self.last_rtt == old(self).last_rtt,
    {
        packet.mac1 = b2s_keyed_mac_16::<H>(&self.params.sending_mac1_key, packet.until_mac1().as_slice());

        packet.mac2 = if let Some(cookie) = &self.cookies.write_cookie {
            b2s_keyed_mac_16::<H>(cookie, packet.until_mac2().as_slice())
        } else {
            [0u8; 16]
        };
        proof { if self.cookies.write_cookie is None { zeros_are(packet.mac2@); } }

        self.cookies.index = local_index;
        self.cookies.last_mac1 = Some(packet.mac1);
    }

    /// What sending the initiation `m`, stamped at `reading`, leaves.
    pub open spec fn offered(&self, old: Handshake<R>, m: WgHandshakeInit, secret: Bytes, reading: nat) -> bool {
        &&& self.wf() && self.same_party(old) && self.previous == old.state && self.last_handshake_timestamp == old.last_handshake_timestamp
        &&& m@ == initiation(old.id(), m.sender_idx, secret, old.stamper.date(reading), old.cookies.cookie())
        &&& self.state.sent() == Some((m.sender_idx, Pending { secret, at: initiated(old.id(), secret, m@) }))
        &&& self.cookies.cookie() == old.cookies.cookie() && self.cookies.asked() == Some((m.sender_idx, m.mac1@))
        &&& old.apart(m.sender_idx) && self.last_rtt == old.last_rtt
    }

    // [port, T1] [port, T2] [port, T6] [port, T7] [port, T11]
    #[verifier::spinoff_prover]
    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, Tracked(turn): Tracked<&mut Turn>, Tracked(page): Tracked<&mut Page>) -> (r: (WgHandshakeInit, Ghost<nat>))
        requires old(self).wf(), !old(turn).holds(), old(page).id() == old(self).index_table.id().book,
        ensures
            *turn == *old(turn),
            old(host).clock() <= r.1@ <= host.clock(), host.drawn() == old(host).drawn().push(host.drawn().last()), r.1@ < horizon(),
            host.looks() <= old(host).looks() + 2, host.dates() == old(host).dates(), drew(*old(page), *page, r.0.sender_idx),
            self.offered(*old(self), r.0, host.drawn().last(), r.1@), self.state->InitSent_0.time_sent.t == host.clock(),
    {
        proof { constants(); one_octet(); }
        let mut handshake = WgHandshakeInit::new();

        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));
        self.differs(&mut local_index);
        let local_index_val = local_index.value();

        // initiator.chaining_key = HASH(CONSTRUCTION)
        let mut chaining_key = INITIAL_CHAIN_KEY;
        // initiator.hash = HASH(HASH(initiator.chaining_key || IDENTIFIER) || responder.static_public)
        let mut hash = INITIAL_CHAIN_HASH;
        hash = b2s_hash::<H>(&hash, self.params.peer_static_public.as_bytes());
        // initiator.ephemeral_private = DH_GENERATE()
        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);
        let ghost secret = ephemeral_private@;
        // msg.message_type = 1
        // msg.reserved_zero = { 0, 0, 0 }
        // msg.sender_index = little_endian(initiator.sender_index)
        handshake.sender_idx = local_index_val;
        // msg.unencrypted_ephemeral = DH_PUBKEY(initiator.ephemeral_private)
        handshake.unencrypted_ephemeral = *x25519::PublicKey::from_secret::<H>(&ephemeral_private).as_bytes();
        // initiator.hash = HASH(initiator.hash || msg.unencrypted_ephemeral)
        hash = b2s_hash::<H>(&hash, &handshake.unencrypted_ephemeral);
        proof { kdf_is(chaining_key@, handshake.unencrypted_ephemeral@); }
        // temp = HMAC(initiator.chaining_key, msg.unencrypted_ephemeral)
        // initiator.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(
            &b2s_hmac::<H>(&chaining_key, &handshake.unencrypted_ephemeral),
            &[0x01],
        );
        // temp = HMAC(initiator.chaining_key, DH(initiator.ephemeral_private, responder.static_public))
        let ephemeral_shared = ephemeral_private.diffie_hellman::<H>(&self.params.peer_static_public);
        proof { kdf_is(chaining_key@, ephemeral_shared@); }
        let temp = b2s_hmac::<H>(&chaining_key, ephemeral_shared.as_bytes());
        // initiator.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // key = HMAC(temp, initiator.chaining_key || 0x2)
        let key = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);
        // msg.encrypted_static = AEAD(key, 0, initiator.static_public, initiator.hash)
        aead_chacha20_seal::<H, 48>(
            &mut handshake.encrypted_static,
            &key,
            0,
            self.params.static_public.as_bytes(),
            &hash,
        );
        // initiator.hash = HASH(initiator.hash || msg.encrypted_static)
        hash = b2s_hash::<H>(&hash, &handshake.encrypted_static);
        proof { kdf_is(chaining_key@, self.params.static_shared@); }
        // temp = HMAC(initiator.chaining_key, DH(initiator.static_private, responder.static_public))
        let temp = b2s_hmac::<H>(&chaining_key, self.params.static_shared.as_bytes());
        // initiator.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // key = HMAC(temp, initiator.chaining_key || 0x2)
        let key = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);
        // msg.encrypted_timestamp = AEAD(key, 0, TAI64N(), initiator.hash)
        let timestamp = self.stamper.stamp(host);
        let ghost reading = host.clock();
        aead_chacha20_seal::<H, 28>(
            &mut handshake.timestamp,
            &key,
            0,
            &timestamp,
            &hash,
        );
        // initiator.hash = HASH(initiator.hash || msg.encrypted_timestamp)
        hash = b2s_hash::<H>(&hash, &handshake.timestamp);

        let time_now = Instant::now(host);
        let state = replace(
            &mut self.state,
            HandshakeState::InitSent(HandshakeInitSentState {
                local_index,
                chaining_key,
                hash,
                ephemeral_private,
                time_sent: time_now,
            }),
        );
        replace(&mut self.previous, state).free(Tracked(turn));

        self.init_mac1_and_mac2::<H>(&mut handshake, local_index_val);

        (handshake, Ghost(reading))
    }

    // [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11]
    #[verifier::spinoff_prover]
    fn format_handshake_response<H: Host>(&mut self, host: &mut H, Ghost(m): Ghost<Initiation>, Tracked(turn): Tracked<&mut Turn>, Tracked(page): Tracked<&mut Page>) -> (r: (WgHandshakeResp, Session<R>))
        requires
            !old(turn).holds(), old(page).id() == old(self).index_table.id().book,
            old(self).params.wf(), old(self).stamper.wf(), old(self).previous.wf(old(self).index_table), old(self).cookies.last_mac1 is None ==> old(self).cookies.index == 0,
            old(self).state matches HandshakeState::InitReceived { hash, chaining_key, peer_ephemeral_public, peer_index }
                && responded(old(self).id(), m) == (Transcript { hash: hash@, chain: chaining_key@ }) && peer_ephemeral_public@ == m.ephemeral && peer_index == m.sender,
        ensures
            *turn == *old(turn),
            old(host).clock() == host.clock(), host.drawn() == old(host).drawn().push(host.drawn().last()),
            old(host).looks() == host.looks(), old(host).dates() == host.dates(), drew(*old(page), *page, r.0.sender_idx),
            self.wf(), self.same_party(*old(self)), self.state is None, self.previous == old(self).previous,
            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,
            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((r.0.sender_idx, r.0.mac1@)),
            r.0@ == response(old(self).id(), m, r.0.sender_idx, host.drawn().last(), old(self).cookies.cookie()),
            r.1.receiving_index.wf(), r.1.receiving_index.table.id() == self.index_table.id(), r.1.receiving_index.value == r.0.sender_idx,
            self.apart(r.0.sender_idx), r.1.sending_index == m.sender, (r.1.receiver@, r.1.sender@) == responder_keys(old(self).id(), m, host.drawn().last()),
            r.1.sending_key_counter == 0, r.1.receiving_key_counter.is(Set::empty(), 0),
    {
        proof { constants(); one_octet(); }
        let state = replace(&mut self.state, HandshakeState::None);
        let (mut chaining_key, mut hash, peer_ephemeral_public, peer_index) = match state {
            HandshakeState::InitReceived {
                chaining_key,
                hash,
                peer_ephemeral_public,
                peer_index,
            } => (chaining_key, hash, peer_ephemeral_public, peer_index),
            _ => {
                vstd::pervasive::unreached()
            }
        };

        // responder.ephemeral_private = DH_GENERATE()
        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);
        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));
        self.differs(&mut local_index);
        let local_index_val = local_index.value();
        // msg.message_type = 2
        // msg.reserved_zero = { 0, 0, 0 }
        let mut resp = WgHandshakeResp::new(
            local_index_val,
            peer_index,
            *x25519::PublicKey::from_secret::<H>(&ephemeral_private).as_bytes(),
        );
        // msg.sender_index = little_endian(responder.sender_index)
        // msg.receiver_index = little_endian(initiator.sender_index)
        // msg.unencrypted_ephemeral = DH_PUBKEY(initiator.ephemeral_private)
        // responder.hash = HASH(responder.hash || msg.unencrypted_ephemeral)
        hash = b2s_hash::<H>(&hash, &resp.unencrypted_ephemeral);
        proof { kdf_is(chaining_key@, resp.unencrypted_ephemeral@); }
        // temp = HMAC(responder.chaining_key, msg.unencrypted_ephemeral)
        let temp = b2s_hmac::<H>(&chaining_key, &resp.unencrypted_ephemeral);
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // temp = HMAC(responder.chaining_key, DH(responder.ephemeral_private, initiator.ephemeral_public))
        let ephemeral_shared = ephemeral_private.diffie_hellman::<H>(&peer_ephemeral_public);
        proof { kdf_is(chaining_key@, ephemeral_shared@); }
        let temp = b2s_hmac::<H>(&chaining_key, ephemeral_shared.as_bytes());
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        proof { kdf_is(chaining_key@, dh(ephemeral_private@, self.params.peer_static_public@)); }
        // temp = HMAC(responder.chaining_key, DH(responder.ephemeral_private, initiator.static_public))
        let temp = b2s_hmac::<H>(
            &chaining_key,
            ephemeral_private
                .diffie_hellman::<H>(&self.params.peer_static_public)
                .as_bytes(),
        );
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        proof { kdf_is(chaining_key@, self.id().psk); }
        // temp = HMAC(responder.chaining_key, preshared_key)
        let temp = b2s_hmac::<H>(&chaining_key, &self.params.preshared_key_bytes());
        // responder.chaining_key = HMAC(temp, 0x1)
        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);
        // temp2 = HMAC(temp, responder.chaining_key || 0x2)
        let temp2 = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);
        // key = HMAC(temp, temp2 || 0x3)
        let key = b2s_hmac2::<H>(&temp, &temp2, &[0x03]);
        // responder.hash = HASH(responder.hash || temp2)
        hash = b2s_hash::<H>(&hash, &temp2);
        // msg.encrypted_nothing = AEAD(key, 0, [empty], responder.hash)
        aead_chacha20_seal::<H, 16>(&mut resp.encrypted_nothing, &key, 0, &no_aad(), &hash);

        // Derive keys
        // temp1 = HMAC(initiator.chaining_key, [empty])
        // temp2 = HMAC(temp1, 0x1)
        // temp3 = HMAC(temp1, temp2 || 0x2)
        // initiator.sending_key = temp2
        // initiator.receiving_key = temp3
        // initiator.sending_key_counter = 0
        // initiator.receiving_key_counter = 0
        proof { kdf_is(chaining_key@, seq![]); }
        let temp1 = b2s_hmac::<H>(&chaining_key, &no_aad());
        let temp2 = b2s_hmac::<H>(&temp1, &[0x01]);
        let temp3 = b2s_hmac2::<H>(&temp1, &temp2, &[0x02]);

        self.init_mac1_and_mac2_resp::<H>(&mut resp, local_index_val);

        (resp, Session::new(local_index, peer_index, temp2, temp3))
    }
}

} // verus!
