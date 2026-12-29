//! Section 5.4: the functions the protocol is stated with, and what both ends compute with them during a handshake (5.4.2 to 5.4.5).
//! Nothing is assumed of the functions: they are names for what the host computes.
use vstd::prelude::*;
use vstd::bytes::{spec_u32_to_le_bytes, spec_u64_to_le_bytes};

verus! {

pub type Bytes = Seq<u8>;

pub uninterp spec fn hash(input: Bytes) -> Bytes;
/// Keyed Blake2s with 16 octets of output.
pub uninterp spec fn mac(key: Bytes, input: Bytes) -> Bytes;
pub uninterp spec fn hmac(key: Bytes, input: Bytes) -> Bytes;
pub uninterp spec fn dh(secret: Bytes, public: Bytes) -> Bytes;
/// The public key of a private key.
pub uninterp spec fn public_of(secret: Bytes) -> Bytes;
/// ChaCha20Poly1305 (RFC 7539) under a 12-octet nonce.
pub uninterp spec fn seal(key: Bytes, nonce: Bytes, plain: Bytes, auth: Bytes) -> Bytes;
/// Its inverse: `None` when the tag does not verify.
pub uninterp spec fn open(key: Bytes, nonce: Bytes, sealed: Bytes, auth: Bytes) -> Option<Bytes>;
/// The inverse of XChaCha20Poly1305, for cookies.
pub uninterp spec fn xopen(key: Bytes, nonce: Bytes, sealed: Bytes, auth: Bytes) -> Option<Bytes>;

pub open spec fn zeros(n: nat) -> Bytes { Seq::new(n, |i: int| 0u8) }

/// "its nonce being composed of 32 bits of zeros followed by the 64-bit little-endian value of counter"
pub open spec fn nonce(counter: u64) -> Bytes { zeros(4) + spec_u64_to_le_bytes(counter) }

pub open spec fn aead(key: Bytes, counter: u64, plain: Bytes, auth: Bytes) -> Bytes { seal(key, nonce(counter), plain, auth) }

/// "Sets t0 := Hmac(key, input), t1 := Hmac(t0, 0x1), ti := Hmac(t0, ti-1 || i)": the n-th output of Kdf.
pub open spec fn kdf(n: nat, key: Bytes, input: Bytes) -> Bytes
    decreases n,
{
    let t0 = hmac(key, input);
    if n == 0 { t0 } else if n == 1 { hmac(t0, seq![1u8]) } else { hmac(t0, kdf((n - 1) as nat, key, input) + seq![n as u8]) }
}

/// The first three outputs, written out.
pub proof fn kdf_is(key: Bytes, input: Bytes)
    ensures
        kdf(1, key, input) == hmac(hmac(key, input), seq![1u8]),
        kdf(2, key, input) == hmac(hmac(key, input), kdf(1, key, input) + seq![2u8]),
        kdf(3, key, input) == hmac(hmac(key, input), kdf(2, key, input) + seq![3u8]),
{
    reveal_with_fuel(kdf, 2);
}

/// Hash(Construction). The port proves equality with these constants. Interoperability tests exercise them indirectly.
pub open spec fn first_chain() -> Bytes {
    seq![96, 226, 109, 174, 243, 39, 239, 192, 46, 195, 53, 226, 160, 37, 210, 208, 22, 235, 66, 6, 248,
        114, 119, 245, 45, 56, 209, 152, 139, 120, 205, 54]
}

/// Hash(Hash(Construction) || Identifier).
pub open spec fn first_hash() -> Bytes {
    seq![34, 17, 179, 97, 8, 26, 197, 102, 105, 18, 67, 219, 69, 138, 213, 50, 45, 156, 108, 102, 34,
        147, 232, 183, 14, 225, 156, 101, 186, 7, 158, 243]
}

/// "mac1----"
pub open spec fn label_mac1() -> Bytes { seq![109, 97, 99, 49, 45, 45, 45, 45] }

/// "cookie--"
pub open spec fn label_cookie() -> Bytes { seq![99, 111, 111, 107, 105, 101, 45, 45] }

/// Who this end is: its static keys, the peer's public key, and Q (zeros when there is no pre-shared key, section 5.4).
pub struct Identity { pub secret: Bytes, pub public: Bytes, pub peer: Bytes, pub psk: Bytes }

/// H and C after the first message.
pub struct Transcript { pub hash: Bytes, pub chain: Bytes }

// ---- the first message (5.4.2): `e` is its ephemeral, `es` and `ss` the two Diffie-Hellman results ----

pub open spec fn static_key(e: Bytes, es: Bytes) -> Bytes { kdf(2, kdf(1, first_chain(), e), es) }
pub open spec fn static_auth(responder: Bytes, e: Bytes) -> Bytes { hash(hash(first_hash() + responder) + e) }
pub open spec fn stamp_key(e: Bytes, es: Bytes, ss: Bytes) -> Bytes { kdf(2, kdf(1, kdf(1, first_chain(), e), es), ss) }
pub open spec fn stamp_auth(responder: Bytes, e: Bytes, sealed: Bytes) -> Bytes { hash(static_auth(responder, e) + sealed) }

pub open spec fn after_first(responder: Bytes, e: Bytes, es: Bytes, ss: Bytes, sealed: Bytes, stamp: Bytes) -> Transcript {
    Transcript {
        hash: hash(stamp_auth(responder, e, sealed) + stamp),
        chain: kdf(1, kdf(1, kdf(1, first_chain(), e), es), ss),
    }
}

// ---- the second message (5.4.3): `e` is its ephemeral, `ee` and `se` the two Diffie-Hellman results ----

pub open spec fn mixed(t: Transcript, e: Bytes, ee: Bytes, se: Bytes) -> Bytes { kdf(1, kdf(1, kdf(1, t.chain, e), ee), se) }
pub open spec fn empty_key(t: Transcript, e: Bytes, ee: Bytes, se: Bytes, psk: Bytes) -> Bytes { kdf(3, mixed(t, e, ee, se), psk) }
pub open spec fn empty_auth(t: Transcript, e: Bytes, ee: Bytes, se: Bytes, psk: Bytes) -> Bytes {
    hash(hash(t.hash + e) + kdf(2, mixed(t, e, ee, se), psk))
}

// ---- transport keys (5.4.5) ----

pub open spec fn last_chain(t: Transcript, e: Bytes, ee: Bytes, se: Bytes, psk: Bytes) -> Bytes { kdf(1, mixed(t, e, ee, se), psk) }
/// The initiator sends, and the responder receives, under the first output.
pub open spec fn initiator_sends(t: Transcript, e: Bytes, ee: Bytes, se: Bytes, psk: Bytes) -> Bytes { kdf(1, last_chain(t, e, ee, se, psk), seq![]) }
pub open spec fn responder_sends(t: Transcript, e: Bytes, ee: Bytes, se: Bytes, psk: Bytes) -> Bytes { kdf(2, last_chain(t, e, ee, se, psk), seq![]) }

// ---- timestamps (5.1, 5.4): "the first 8 bytes being a big-endian integer of the number of seconds since 1970 TAI and the last 4 bytes
// being a big-endian integer of the number of nanoseconds from the beginning of that second" ----

/// The `n` octets of `x`, most significant first.
pub open spec fn big_endian(x: nat, n: nat) -> Bytes
    decreases n,
{
    if n == 0 { seq![] } else { big_endian(x / 256, (n - 1) as nat).push((x % 256) as u8) }
}

/// The number that octets denote, most significant first.
pub open spec fn number(b: Bytes) -> nat
    decreases b.len(),
{
    if b.len() == 0 { 0 } else { number(b.drop_last()) * 256 + b.last() as nat }
}

pub open spec fn second() -> nat { 1_000_000_000 }

/// libtai's label of the second `s` after 1970: 2^62 + 10 + s.
pub open spec fn tai64(s: nat) -> nat { 0x4000_0000_0000_000a + s }

/// The timestamp of a time given in nanoseconds after 1970.
pub open spec fn tai64n(ns: nat) -> Bytes { big_endian(tai64(ns / second()), 8) + big_endian(ns % second(), 4) }

pub proof fn big_endian_len(x: nat, n: nat)
    ensures big_endian(x, n).len() == n,
    decreases n,
{
    if n > 0 { big_endian_len(x / 256, (n - 1) as nat); }
}

pub open spec fn power(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * power((n - 1) as nat) }
}

pub proof fn number_of_big_endian(x: nat, n: nat)
    requires x < power(n),
    ensures number(big_endian(x, n)) == x,
    decreases n,
{
    if n > 0 {
        assert(x / 256 < power((n - 1) as nat)) by (nonlinear_arith) requires x < 256 * power((n - 1) as nat);
        number_of_big_endian(x / 256, (n - 1) as nat);
        assert(big_endian(x, n).drop_last() =~= big_endian(x / 256, (n - 1) as nat));
    }
}

pub proof fn number_concat(a: Bytes, b: Bytes)
    ensures number(a + b) == number(a) * power(b.len()) + number(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(number(a) * 1 == number(a));
        assert(power(b.len()) == 1 && number(b) == 0);
    } else {
        number_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        let (x, p, y) = (number(a), power((b.len() - 1) as nat), number(b.drop_last()));
        assert(b.drop_last().len() == (b.len() - 1) as nat);
        assert((a + b).last() == b.last());
        assert(number(a + b) == (x * p + y) * 256 + b.last() as nat);
        assert(power(b.len()) == 256 * p);
        assert((x * p + y) * 256 == x * (256 * p) + y * 256) by (nonlinear_arith);
    }
}

/// Times that a timestamp can hold.
pub open spec fn stampable(ns: nat) -> bool { ns / second() < 0x4000_0000_0000_0000 }

/// A timestamp denotes its time, so a later time has a greater timestamp.
pub proof fn number_of_stamp(ns: nat)
    requires stampable(ns),
    ensures number(tai64n(ns)) == tai64(ns / second()) * 0x1_0000_0000 + ns % second(), tai64n(ns).len() == 12,
{
    let (hi, lo) = (big_endian(tai64(ns / second()), 8), big_endian(ns % second(), 4));
    big_endian_len(tai64(ns / second()), 8);
    big_endian_len(ns % second(), 4);
    reveal_with_fuel(power, 9);
    assert(power(8) == 0x1_0000_0000_0000_0000 && power(4) == 0x1_0000_0000) by (compute);
    number_of_big_endian(tai64(ns / second()), 8);
    number_of_big_endian(ns % second(), 4);
    number_concat(hi, lo);
}

pub proof fn later_is_greater(a: nat, b: nat)
    requires a < b, stampable(b),
    ensures number(tai64n(a)) < number(tai64n(b)),
{
    assert(a / second() <= b / second()) by (nonlinear_arith) requires a < b, second() == 1_000_000_000;
    number_of_stamp(a);
    number_of_stamp(b);
}

} // verus!
