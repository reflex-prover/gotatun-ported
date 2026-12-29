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
use crate::protocol::WireGuard::messages::{Data, Why};
use crate::protocol::WireGuard::state::{self as model, judge_under, message_limit, window};
use super::bytes::{counter_nonce, no_aad};
use super::errors::{why, WireGuardError};
use super::host::{Host, Rng};
use super::index_table::Index;
use super::lock::Turn;
use super::packet::{Packet, WgData, WgDataHeader};

verus! {

/// The maximum number of transport data messages that may be sent or received under a single
/// session key, per section 6.2 of the [whitepaper](https://www.wireguard.com/papers/wireguard.pdf)
/// (`Reject-After-Messages = 2^64 - 2^13 - 1`).
/// Refusing to use a counter at or beyond this value guarantees the 64-bit AEAD nonce can never
/// wrap within this session. Separate sessions have separate counters.
// [port, T11] [port, T14]
pub(super) exec const REJECT_AFTER_MESSAGES: u64
    ensures REJECT_AFTER_MESSAGES == message_limit(),
{
    assert(1u64 << 13 == 8192) by (bit_vector);
    u64::MAX - (1 << 13)
}

// [port, T6] keys as their octets. [port, T8] the counter and the window without the atomic and the lock
pub struct Session<R: Rng> {
    pub receiving_index: Index<R>,
    pub sending_index: u32,
    pub receiver: [u8; 32],
    pub sender: [u8; 32],
    pub sending_key_counter: u64,
    pub receiving_key_counter: ReceivingKeyCounterValidator,
}

// Receiving buffer constants
// [port, T14]
pub(super) const WORD_SIZE: u64 = 64;
// 64*128 = 8192, matching the WireGuard replay window in both the Linux kernel and wireguard-go
pub(super) const N_WORDS: u64 = 128;
pub(super) const N_BITS: u64 = WORD_SIZE * N_WORDS;

// [port, T4] [port, T14]
pub struct ReceivingKeyCounterValidator {
    /// In order to avoid replays while allowing for some reordering of the packets, we keep a
    /// bitmap of received packets, and the value of the highest counter
    pub next: u64,
    /// Used to estimate packet loss
    pub receive_cnt: u64,
    pub bitmap: [u64; 128],
}

// ---- the bitmap ----

pub open spec fn word_of(k: int) -> int { (k % 8192) / 64 }

/// The bit for counter `k`.
pub open spec fn bit(b: Seq<u64>, k: int) -> bool { (b[word_of(k)] >> ((k % 64) as u64)) & 1 == 1 }

proof fn bit_set(w: u64, b: u64, c: u64)
    requires b < 64, c < 64,
    ensures ((w | (1u64 << b)) >> c) & 1 == 1 <==> c == b || (w >> c) & 1 == 1,
{
    assert(((w | (1u64 << b)) >> c) & 1 == 1 <==> c == b || (w >> c) & 1 == 1) by (bit_vector) requires b < 64, c < 64;
}

proof fn bit_clear(w: u64, b: u64, c: u64)
    requires b < 64, c < 64,
    ensures ((w & !(1u64 << b)) >> c) & 1 == 1 <==> c != b && (w >> c) & 1 == 1,
{
    assert(((w & !(1u64 << b)) >> c) & 1 == 1 <==> c != b && (w >> c) & 1 == 1) by (bit_vector) requires b < 64, c < 64;
}

proof fn bit_zero(c: u64)
    ensures (0u64 >> c) & 1 == 0,
{
    assert((0u64 >> c) & 1 == 0) by (bit_vector);
}

/// Two counters have one bit exactly when they differ by a multiple of the window.
proof fn same_bit(k: int, l: int)
    requires 0 <= k, 0 <= l,
    ensures
        0 <= word_of(k) < 128, 0 <= k % 64 < 64, (k % 8192) % 64 == k % 64,
        word_of(k) == word_of(l) && k % 64 == l % 64 <==> k % 8192 == l % 8192,
{
    split(k);
    split(l);
}

/// `k % 8192` is 64 times the word, and the place in the word.
proof fn split(k: int)
    requires 0 <= k,
    ensures 0 <= word_of(k) < 128, 0 <= k % 64 < 64, (k % 8192) % 64 == k % 64, k % 8192 == 64 * word_of(k) + k % 64,
{
    let (q, r) = (k / 8192, k % 8192);
    assert(k == 8192 * q + r && 0 <= r < 8192);
    assert(r == 64 * (r / 64) + r % 64);
    assert(k == 64 * (128 * q + r / 64) + r % 64);
    assert(k % 64 == r % 64);
}

impl ReceivingKeyCounterValidator {
    /// It remembers that the counters `got` were accepted: exactly, for those that are not too old.
    pub open spec fn is(&self, got: Set<nat>, next: nat) -> bool {
        &&& self.next == next && next <= message_limit()
        &&& self.receive_cnt == got.len()
        &&& forall|c: nat| #[trigger] got.contains(c) ==> c < next
        &&& forall|c: nat| c < next && next <= c + 8192 ==> bit(self.bitmap@, c as int) == #[trigger] got.contains(c)
        // and it holds nothing of the counters still to come
        &&& forall|k: int| next <= k < 8192 ==> !#[trigger] bit(self.bitmap@, k)
    }

    // [port, T5] `Default`
    pub(super) fn default() -> (v: Self)
        ensures v.is(Set::empty(), 0),
    {
        // `derive(Default)` only covers arrays up to length 32, so implement it by hand.
        proof { all_clear_everywhere(); }
        Self {
            next: 0,
            receive_cnt: 0,
            bitmap: [0u64; 128],
        }
    }

    // [port, T11] [port, T14]
    fn set_bit(&mut self, idx: u64)
        ensures
            self.next == old(self).next, self.receive_cnt == old(self).receive_cnt,
            forall|k: int| 0 <= k ==> #[trigger] bit(self.bitmap@, k) == (k % 8192 == idx % 8192 || bit(old(self).bitmap@, k)),
    {
        let bit_idx = idx % N_BITS;
        let word = (bit_idx / WORD_SIZE) as usize;
        let bit = (bit_idx % WORD_SIZE) as usize;
        self.bitmap[word] |= 1 << bit;
        proof {
            let (b, a) = (old(self).bitmap@, self.bitmap@);
            assert(a =~= b.update(word as int, b[word as int] | (1u64 << (bit as u64))));
            assert forall|k: int| 0 <= k implies #[trigger] super::session::bit(a, k) == (k % 8192 == idx % 8192 || super::session::bit(b, k)) by {
                same_bit(k, idx as int);
                if word_of(k) == word { bit_set(b[word as int], bit as u64, (k % 64) as u64); }
            }
        }
    }

    // [port, T11] [port, T14]
    fn clear_bit(&mut self, idx: u64)
        ensures
            self.next == old(self).next, self.receive_cnt == old(self).receive_cnt,
            forall|k: int| 0 <= k ==> #[trigger] bit(self.bitmap@, k) == (k % 8192 != idx % 8192 && bit(old(self).bitmap@, k)),
    {
        let bit_idx = idx % N_BITS;
        let word = (bit_idx / WORD_SIZE) as usize;
        let bit = (bit_idx % WORD_SIZE) as usize;
        self.bitmap[word] &= !(1u64 << bit);
        proof {
            let (b, a) = (old(self).bitmap@, self.bitmap@);
            assert(a =~= b.update(word as int, b[word as int] & !(1u64 << (bit as u64))));
            assert forall|k: int| 0 <= k implies #[trigger] super::session::bit(a, k) == (k % 8192 != idx % 8192 && super::session::bit(b, k)) by {
                same_bit(k, idx as int);
                if word_of(k) == word { bit_clear(b[word as int], bit as u64, (k % 64) as u64); }
            }
        }
    }

    /// Clear the word that contains idx
    // [port, T11] [port, T14]
    fn clear_word(&mut self, idx: u64)
        ensures
            self.next == old(self).next, self.receive_cnt == old(self).receive_cnt,
            forall|k: int| 0 <= k ==> #[trigger] bit(self.bitmap@, k) == (word_of(k) != word_of(idx as int) && bit(old(self).bitmap@, k)),
    {
        let bit_idx = idx % N_BITS;
        let word = (bit_idx / WORD_SIZE) as usize;
        self.bitmap[word] = 0;
        proof {
            let (b, a) = (old(self).bitmap@, self.bitmap@);
            assert(a =~= b.update(word as int, 0u64));
            assert forall|k: int| 0 <= k implies #[trigger] bit(a, k) == (word_of(k) != word_of(idx as int) && bit(b, k)) by {
                same_bit(k, idx as int);
                if word_of(k) == word { bit_zero((k % 64) as u64); }
            }
        }
    }

    /// Returns true if bit is set, false otherwise
    // [port, T11] [port, T14]
    fn check_bit(&self, idx: u64) -> (r: bool)
        ensures r == bit(self.bitmap@, idx as int),
    {
        let bit_idx = idx % N_BITS;
        let word = (bit_idx / WORD_SIZE) as usize;
        let bit = (bit_idx % WORD_SIZE) as usize;
        proof { same_bit(idx as int, idx as int); }
        ((self.bitmap[word] >> bit) & 1) == 1
    }

    /// Returns true if the counter was not yet received, and is not too far back
    // [port, T11] [port, T14]
    fn will_accept(&self, counter: u64, Ghost(got): Ghost<Set<nat>>) -> (r: Result<(), WireGuardError>)
        requires self.is(got, self.next as nat), counter < message_limit(),
        ensures match r {
            Ok(_) => counter + window() >= self.next && !got.contains(counter as nat),
            Err(e) => if counter + window() < self.next { why(e) == Some(Why::TooOld) } else { got.contains(counter as nat) && why(e) == Some(Why::Repeated) },
        },
    {
        if counter >= self.next {
            // As long as the counter is growing no replay took place for sure
            return Ok(());
        }
        if counter + N_BITS < self.next {
            // Drop if too far back
            return Err(WireGuardError::InvalidCounter);
        }
        if self.check_bit(counter) {
            Err(WireGuardError::DuplicateCounter)
        } else {
            Ok(())
        }
    }

    /// Marks the counter as received, and returns true if it is still good (in case during
    /// decryption something changed)
    // `iter_mut` as a loop over the indices
    // [port, T3]
    #[verifier::spinoff_prover]
    fn mark_did_receive(&mut self, counter: u64, Ghost(got): Ghost<Set<nat>>) -> (r: Result<(), WireGuardError>)
        requires old(self).is(got, old(self).next as nat), counter < message_limit(),
        ensures
            r is Ok <==> counter + window() >= old(self).next && !got.contains(counter as nat),
            r is Err ==> *self == *old(self),
            r is Ok ==> self.receive_cnt == old(self).receive_cnt && self.marked(got.insert(counter as nat))
                && self.next == if counter >= old(self).next { counter + 1 } else { old(self).next as int },
    {
        hide(bit);
        hide(word_of);
        let ghost (b, n) = (self.bitmap@, self.next as int);
        if counter + N_BITS < self.next {
            // Drop if too far back
            return Err(WireGuardError::InvalidCounter);
        }
        if counter == self.next {
            // Usually the packets arrive in order, in that case we simply mark the bit and
            // increment the counter
            self.set_bit(counter);
            self.next += 1;
            return Ok(());
        }
        if counter < self.next {
            // A packet arrived out of order, check if it is valid, and mark
            if self.check_bit(counter) {
                return Err(WireGuardError::InvalidCounter);
            }
            self.set_bit(counter);
            return Ok(());
        }
        // Packets where dropped, or maybe reordered, skip them and mark unused
        if counter - self.next >= N_BITS {
            // Too far ahead, clear all the bits
            for c in 0..128
                invariant
                    self.next == n, self.receive_cnt == old(self).receive_cnt, forall|w: int| 0 <= w < c ==> self.bitmap@[w] == 0,
            {
                self.bitmap[c] = 0;
            }
            proof { all_clear(self.bitmap@); }
        } else {
            let mut i = self.next;
            while !i.is_multiple_of(WORD_SIZE) && i < counter
                invariant
                    self.next == n, self.receive_cnt == old(self).receive_cnt, n <= i <= counter, counter - n < 8192,
                    kept(b, self.bitmap@, n, i as int, counter as int),
                decreases counter - i,
            {
                // Clear until i aligned to word size
                let ghost was = self.bitmap@;
                self.clear_bit(i);
                proof { kept_bit(b, was, self.bitmap@, n, i as int, counter as int); }
                i += 1;
            }
            while i + WORD_SIZE < counter
                invariant
                    self.next == n, self.receive_cnt == old(self).receive_cnt, n <= i <= counter, counter - n < 8192, counter < message_limit(),
                    i % 64 == 0 || i == counter, kept(b, self.bitmap@, n, i as int, counter as int),
                decreases counter - i,
            {
                // Clear whole word at a time
                let ghost was = self.bitmap@;
                self.clear_word(i);
                proof {
                    kept_word(b, was, self.bitmap@, n, i as int, counter as int);
                    next_word(i);
                }
                i = (i + WORD_SIZE) & 0u64.wrapping_sub(WORD_SIZE);
            }
            while i < counter
                invariant
                    self.next == n, self.receive_cnt == old(self).receive_cnt, n <= i <= counter, counter - n < 8192,
                    kept(b, self.bitmap@, n, i as int, counter as int),
                decreases counter - i,
            {
                // Clear any remaining bits
                let ghost was = self.bitmap@;
                self.clear_bit(i);
                proof { kept_bit(b, was, self.bitmap@, n, i as int, counter as int); }
                i += 1;
            }
        }
        self.set_bit(counter);
        self.next = counter + 1;
        Ok(())
    }

    /// `is`, before the accepted counter is counted.
    pub open spec fn marked(&self, got: Set<nat>) -> bool {
        &&& self.next <= message_limit()
        &&& forall|c: nat| #[trigger] got.contains(c) ==> c < self.next
        &&& forall|c: nat| c < self.next && self.next <= c + 8192 ==> bit(self.bitmap@, c as int) == #[trigger] got.contains(c)
        &&& forall|k: int| self.next <= k < 8192 ==> !#[trigger] bit(self.bitmap@, k)
    }
}

/// While the bits of the counters from `n` to `i` are cleared, those that the window up to `counter` still needs keep their value.
spec fn kept(old: Seq<u64>, new: Seq<u64>, n: int, i: int, counter: int) -> bool {
    &&& forall|k: int| n <= k < i ==> !#[trigger] bit(new, k)
    &&& forall|k: int| 0 <= k < n && counter < k + 8192 ==> #[trigger] bit(new, k) == bit(old, k)
    &&& forall|k: int| n <= k < 8192 ==> !#[trigger] bit(new, k)
}

/// `new` is `old` with the word of `i` cleared: 64 counters more, and none that the window needs.
proof fn kept_word(b: Seq<u64>, old: Seq<u64>, new: Seq<u64>, n: int, i: int, counter: int)
    requires
        kept(b, old, n, i, counter), 0 <= n <= i, i % 64 == 0, i + 64 < counter, counter - n < 8192,
        forall|k: int| 0 <= k ==> #[trigger] bit(new, k) == (word_of(k) != word_of(i) && bit(old, k)),
    ensures kept(b, new, n, i + 64, counter),
{
    hide(bit);
    hide(word_of);
    assert forall|k: int| n <= k < i + 64 implies !#[trigger] bit(new, k) by {
        if k >= i { same_word(k, i); } else { assert(!bit(old, k)); }
    }
    assert forall|k: int| 0 <= k < n && counter < k + 8192 implies #[trigger] bit(new, k) == bit(b, k) by {
        assert(bit(old, k) == bit(b, k));
        other_word(k, i);
    }
}

proof fn same_word(k: int, i: int)
    requires 0 <= i <= k < i + 64, i % 64 == 0,
    ensures word_of(k) == word_of(i),
{
    let (q, t, d) = (i / 8192, i % 8192, k - i);
    assert(i == 8192 * q + t && t % 64 == 0 && t <= 8128);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(k, 8192, q, t + d);
    assert(t == 64 * (t / 64));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t + d, 64, t / 64, d);
}

proof fn other_word(k: int, i: int)
    requires 0 <= k < i, i % 64 == 0, i + 64 < k + 8192,
    ensures word_of(k) != word_of(i),
{
    let (q, r, p, t) = (k / 8192, k % 8192, i / 8192, i % 8192);
    assert(k == 8192 * q + r && i == 8192 * p + t && t % 64 == 0);
    assert(p == q || p == q + 1);
    if p == q { assert(r < t); assert(r / 64 < t / 64); } else { assert(t + 64 < r); assert(t / 64 < r / 64); }
}

proof fn kept_bit(b: Seq<u64>, old: Seq<u64>, new: Seq<u64>, n: int, i: int, counter: int)
    requires
        kept(b, old, n, i, counter), 0 <= n <= i, i < counter, counter - n < 8192,
        forall|k: int| 0 <= k ==> #[trigger] bit(new, k) == (k % 8192 != i % 8192 && bit(old, k)),
    ensures kept(b, new, n, i + 1, counter),
{
    assert forall|k: int| n <= k < i + 1 implies !#[trigger] bit(new, k) by { if k < i { assert(!bit(old, k)); } }
    assert forall|k: int| 0 <= k < n && counter < k + 8192 implies #[trigger] bit(new, k) == bit(b, k) by {
        assert(bit(old, k) == bit(b, k));
    }
}

proof fn all_clear(b: Seq<u64>)
    requires forall|w: int| 0 <= w < 128 ==> b[w] == 0,
    ensures forall|k: int| 0 <= k ==> !#[trigger] bit(b, k),
{
    assert forall|k: int| 0 <= k implies !#[trigger] bit(b, k) by { bit_zero((k % 64) as u64); }
}

proof fn all_clear_everywhere()
    ensures forall|b: Seq<u64>, k: int| (forall|w: int| 0 <= w < 128 ==> b[w] == 0) && 0 <= k ==> !#[trigger] bit(b, k),
{
    assert forall|b: Seq<u64>, k: int| (forall|w: int| 0 <= w < 128 ==> b[w] == 0) && 0 <= k implies !#[trigger] bit(b, k) by { all_clear(b); }
}

proof fn next_word(i: u64)
    requires i % 64 == 0, i < 0xffff_ffff_ffff_ff00,
    ensures ((i + 64) as u64) & 0u64.wrapping_sub(64) == i + 64,
{
    let x = (i + 64) as u64;
    assert(0u64.wrapping_sub(64) == 0xffff_ffff_ffff_ffc0);
    assert(x & 0xffff_ffff_ffff_ffc0 == x) by (bit_vector) requires x % 64 == 0;
}

/// Counters below `next` are at most `next` many.
proof fn few(got: Set<nat>, next: nat)
    requires forall|c: nat| #[trigger] got.contains(c) ==> c < next,
    ensures got.len() <= next,
    decreases next,
{
    if next == 0 { assert(got =~= Set::empty()); } else {
        let m = (next - 1) as nat;
        let r = got.remove(m);
        assert forall|c: nat| #[trigger] r.contains(c) implies c < m by { assert(got.contains(c)); }
        few(r, m);
    }
}

impl<R: Rng> Session<R> {
    /// It is the model's session `x`.
    pub open spec fn is(&self, x: model::Session) -> bool {
        &&& self.receiving_index.wf()
        &&& self.sending_index == x.peer && self.receiver@ == x.recv && self.sender@ == x.send
        &&& self.sending_key_counter == x.sent
        &&& self.receiving_key_counter.is(x.got, x.next)
    }

    // [port, T5] [port, T6] [port, T8]
    pub(super) fn new(
        local_index: Index<R>,
        sending_index: u32,
        receiving_key: [u8; 32],
        sending_key: [u8; 32],
    ) -> (s: Session<R>)
        ensures
            s.receiving_index == local_index, s.sending_index == sending_index, s.receiver == receiving_key, s.sender == sending_key,
            s.sending_key_counter == 0, s.receiving_key_counter.is(Set::empty(), 0),
    {
        Session {
            receiving_index: local_index,
            sending_index,
            receiver: receiving_key,
            sender: sending_key,
            sending_key_counter: 0,
            receiving_key_counter: ReceivingKeyCounterValidator::default(),
        }
    }

    /// Returns true if receiving counter is good to use
    // [port, T8]
    fn receiving_counter_quick_check(&self, counter: u64, Ghost(x): Ghost<model::Session>) -> (r: Result<(), WireGuardError>)
        requires self.is(x), counter < message_limit(),
        ensures match r {
            Ok(_) => counter + window() >= x.next && !x.got.contains(counter as nat),
            Err(e) => if counter + window() < x.next { why(e) == Some(Why::TooOld) } else { x.got.contains(counter as nat) && why(e) == Some(Why::Repeated) },
        },
    {
        self.receiving_key_counter.will_accept(counter, Ghost(x.got))
    }

    /// Returns true if receiving counter is good to use, and marks it as used {
    // [port, T8]
    fn receiving_counter_mark(&mut self, counter: u64, Ghost(x): Ghost<model::Session>) -> (r: Result<(), WireGuardError>)
        requires old(self).is(x), counter < message_limit(), counter + window() >= x.next, !x.got.contains(counter as nat),
        ensures r is Ok, self.is(model::taken(x, counter as nat)), self.receiving_index == old(self).receiving_index,
    {
        let ret = self.receiving_key_counter.mark_did_receive(counter, Ghost(x.got));
        proof {
            few(x.got.insert(counter as nat), self.receiving_key_counter.next as nat);
        }
        if ret.is_ok() {
            self.receiving_key_counter.receive_cnt += 1;
        }
        ret
    }

    /// Encapsulate `packet` into a [`WgData`].
    ///
    /// Returns `Err(packet)` (the original, un-encapsulated packet) once the sending counter has
    /// reached `REJECT_AFTER_MESSAGES`: the session must then be replaced by a fresh handshake
    /// before more transport data can be sent, so the AEAD nonce can never wrap.
    // [port, T2] [port, T5] [port, T6] [port, T8]
    pub(super) fn format_packet_data<H: Host>(&mut self, packet: Packet) -> (r: Result<WgData, Packet>)
        ensures
            old(self).sending_key_counter >= message_limit() ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),
            old(self).sending_key_counter < message_limit() ==> (r matches Ok(d) && d@ == (Data {
                receiver: old(self).sending_index, counter: old(self).sending_key_counter,
                packet: aead(old(self).sender@, old(self).sending_key_counter, packet@, seq![]),
            }) && d@.packet.len() == packet@.len() + 16
                && *self == (Session { sending_key_counter: (old(self).sending_key_counter + 1) as u64, ..*old(self) })),
    {
        // Check before incrementing so an exhausted counter is never advanced (and thus can never
        // wrap back around to a previously used value).
        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {
            return Err(packet);
        }
        let sending_key_counter = self.sending_key_counter;
        self.sending_key_counter += 1;

        // Initialize wireguard header.
        let header = WgDataHeader { receiver_idx: self.sending_index, counter: sending_key_counter };

        let nonce = counter_nonce(sending_key_counter);

        // Encrypt the inner packet+padding.
        let sealed = H::seal(&self.sender, nonce, packet.buf.as_slice(), no_aad().as_slice());

        Ok(WgData { header, encrypted_encapsulated_packet_and_tag: sealed })
    }

    /// Decapsulate `packet` and return the decrypted data.
    // [port, T2] [port, T5] [port, T6] [port, T8]
    pub(super) fn receive_packet_data<H: Host>(
        &mut self,
        packet: WgData,
        Ghost(x): Ghost<model::Session>,
    ) -> (r: Result<Packet, WireGuardError>)
        requires old(self).is(x), packet@.receiver == old(self).receiving_index.value,
        ensures
            match judge_under(x, packet@) {
                Ok(p) => r matches Ok(q) && q@ == p && self.is(model::taken(x, packet@.counter as nat)) && self.receiving_index == old(self).receiving_index,
                Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),
            },
    {
        if packet.header.receiver_idx != self.receiving_index.value() {
            return Err(WireGuardError::WrongIndex);
        }

        let counter = packet.header.counter;

        if counter >= REJECT_AFTER_MESSAGES {
            return Err(WireGuardError::ConnectionExpired);
        }

        // Don't reuse counters, in case this is a replay attack we want to quickly check the
        // counter without running expensive decryption
        self.receiving_counter_quick_check(counter, Ghost(x))?;

        let nonce = counter_nonce(packet.header.counter);

        // decrypt the data
        let decrypted = match H::open(&self.receiver, nonce, packet.encrypted_encapsulated_packet_and_tag.as_slice(), no_aad().as_slice()) {
            Some(p) => p,
            None => return Err(WireGuardError::InvalidAeadTag),
        };

        let packet = Packet { buf: decrypted };

        // After decryption is done, check counter again, and mark as received
        self.receiving_counter_mark(counter, Ghost(x))?;
        Ok(packet)
    }

    /// Upstream's `Drop` of the index.
    // [port, T7]
    pub(super) fn free(self, Tracked(turn): Tracked<&mut Turn>)
        requires self.receiving_index.wf(), !old(turn).holds(),
        ensures *turn == *old(turn),
    {
        self.receiving_index.free(Tracked(turn));
    }
}

} // verus!
