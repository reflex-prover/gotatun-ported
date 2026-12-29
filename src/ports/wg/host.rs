//! What the host supplies: the clocks, randomness and the cryptographic functions. These contracts are assumptions (host-contract.md).
use std::collections::HashSet;
use vstd::prelude::*;
use crate::protocol::WireGuard::crypto::*;
use super::time::Duration;

verus! {

/// No clock reads this many nanoseconds: 2^61 seconds.
pub open spec fn horizon() -> nat { 0x2000_0000_0000_0000 * 1_000_000_000 }

/// `b` is `a` after at most `n` readings of the steady clock, and nothing else was asked of it.
pub open spec fn only_looked<H: Host>(a: H, b: H, n: nat) -> bool {
    a.clock() <= b.clock() && b.looks() <= a.looks() + n && b.drawn() == a.drawn() && b.dates() == a.dates()
}

pub trait Host: Sized {
    /// The last reading of the steady clock.
    spec fn clock(&self) -> nat;
    /// How often the steady clock was read so far.
    spec fn looks(&self) -> nat;
    /// The ephemeral private keys drawn so far.
    spec fn drawn(&self) -> Seq<Bytes>;
    /// The readings of the wall clock so far.
    spec fn dates(&self) -> Seq<nat>;

    /// `Instant::now()`: the steady clock, in nanoseconds. It never goes back.
    fn now(&mut self) -> (t: Duration)
        ensures
            old(self).clock() <= t, self.clock() == t, t < horizon(), self.looks() == old(self).looks() + 1, self.drawn() == old(self).drawn(),
            self.dates() == old(self).dates();

    /// `SystemTime::now()`: nanoseconds since 1970.
    fn system_time(&mut self) -> (t: Duration)
        ensures
            t < horizon(), self.dates() == old(self).dates().push(t as nat), self.clock() == old(self).clock(), self.looks() == old(self).looks(),
            self.drawn() == old(self).drawn();

    /// `SysRng`: 32 octets.
    fn random_secret(&mut self) -> (s: [u8; 32])
        ensures
            self.drawn() == old(self).drawn().push(s@), self.clock() == old(self).clock(), self.looks() == old(self).looks(),
            self.dates() == old(self).dates();

    /// Blake2s of both, one after the other.
    fn b2s_hash(data1: &[u8], data2: &[u8]) -> (h: [u8; 32])
        ensures h@ == hash(data1@ + data2@);

    fn b2s_hmac(key: &[u8], data1: &[u8]) -> (h: [u8; 32])
        ensures h@ == hmac(key@, data1@);

    fn b2s_hmac2(key: &[u8], data1: &[u8], data2: &[u8]) -> (h: [u8; 32])
        ensures h@ == hmac(key@, data1@ + data2@);

    fn b2s_keyed_mac_16(key: &[u8], data1: &[u8]) -> (h: [u8; 16])
        ensures h@ == mac(key@, data1@);

    fn x25519(secret: &[u8; 32], public: &[u8; 32]) -> (s: [u8; 32])
        ensures s@ == dh(secret@, public@);

    fn x25519_public(secret: &[u8; 32]) -> (p: [u8; 32])
        ensures p@ == public_of(secret@);

    /// ChaCha20Poly1305: the text and its tag.
    fn seal(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (c: Vec<u8>)
        ensures c@ == seal(key@, nonce@, data@, aad@), c@.len() == data@.len() + 16;

    fn open(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>)
        ensures match p {
            Some(p) => open(key@, nonce@, data@, aad@) == Some(p@) && p@.len() + 16 == data@.len(),
            None => open(key@, nonce@, data@, aad@) is None,
        };

    /// XChaCha20Poly1305.
    fn xopen(key: &[u8; 32], nonce: &[u8; 24], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>)
        ensures match p {
            Some(p) => xopen(key@, nonce@, data@, aad@) == Some(p@) && p@.len() + 16 == data@.len(),
            None => xopen(key@, nonce@, data@, aad@) is None,
        };
}

/// A source of random numbers for indices and jitter (`rand`'s `Rng`).
pub trait Rng: Sized {
    /// How many draws from here on hit `taken` before one does not: some number, whatever is taken, if not all is.
    spec fn misses(&self, taken: Set<u32>) -> nat;
    /// The numbers that `next_u32` has given so far.
    spec fn rolled(&self) -> Seq<u32>;

    fn next_u32(&mut self) -> (v: u32)
        ensures
            self.rolled() == old(self).rolled().push(v),
            forall|taken: Set<u32>| #![trigger self.misses(taken)] taken.len() < 0x1_0000_0000 && taken.contains(v) ==> self.misses(taken) < old(self).misses(taken);

    /// All 2^32 indices are in use, so there is none to find: the program stops here, where upstream looks for ever.
    fn exhausted(used: &HashSet<u32>)
        requires used@.len() >= 0x1_0000_0000,
        ensures false;

    /// Uniform between both, which are included.
    fn random_range(&mut self, start: Duration, end: Duration) -> (d: Duration)
        requires start <= end,
        ensures start <= d <= end, self.rolled() == old(self).rolled();
}

} // verus!
