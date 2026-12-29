//! Functions of the standard library that Verus has no specification of.
//! [port, T2] [port, T6]
use vstd::prelude::*;
use vstd::bytes::*;
use crate::protocol::WireGuard::crypto::{big_endian, nonce, number, power, zeros, Bytes};

verus! {

/// `core::mem::replace`
pub(super) fn replace<X>(dest: &mut X, src: X) -> (r: X)
    ensures r == *old(dest), *dest == src,
{
    let mut r = src;
    core::mem::swap(dest, &mut r);
    r
}

/// The next multiple of 16.
pub(super) fn next_multiple_of_16(n: usize) -> (r: usize)
    requires n <= 0xffff,
    ensures r == if n % 16 == 0 { n as int } else { n + (16 - n % 16) },
{
    if n % 16 == 0 { n } else { n + (16 - n % 16) }
}

/// An array of one octet, as a sequence.
pub proof fn one_octet()
    ensures forall|a: [u8; 1]| #[trigger] a@ == seq![a@[0]],
{
    assert forall|a: [u8; 1]| #[trigger] a@ == seq![a@[0]] by { assert(a@ =~= seq![a@[0]]); }
}

pub(super) fn constant_time_eq_n(a: &[u8; 32], b: &[u8; 32]) -> (r: bool)
    ensures r == (a@ == b@),
{
    let mut same = true;
    for i in 0..32
        invariant same == (forall|j: int| 0 <= j < i ==> a@[j] == b@[j]),
    {
        if a[i] != b[i] { same = false; }
    }
    proof { if same { assert(a@ =~= b@); } }
    same
}

/// The nonce of a message with this counter: `nonce[4..12].copy_from_slice(&counter.to_le_bytes())`.
pub(super) fn counter_nonce(counter: u64) -> (n: [u8; 12])
    ensures n@ == nonce(counter),
{
    let le = u64_to_le_bytes(counter);
    let n = [0u8, 0, 0, 0, le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7]];
    assert(n@ =~= nonce(counter));
    n
}

/// `x.to_be_bytes()`, appended.
pub(super) fn push_be_u64(v: &mut Vec<u8>, x: u64)
    ensures v@ == old(v)@ + big_endian(x as nat, 8),
{
    push_be(v, x, 8);
}

pub(super) fn push_be_u32(v: &mut Vec<u8>, x: u32)
    ensures v@ == old(v)@ + big_endian(x as nat, 4),
{
    push_be(v, x as u64, 4);
}

fn push_be(v: &mut Vec<u8>, x: u64, n: u8)
    ensures v@ == old(v)@ + big_endian(x as nat, n as nat),
    decreases n,
{
    if n > 0 {
        push_be(v, x / 256, n - 1);
        v.push((x % 256) as u8);
        assert(v@ =~= old(v)@ + big_endian(x as nat, n as nat));
    } else {
        assert(v@ =~= old(v)@ + big_endian(x as nat, 0));
    }
}

/// `u64::from_be_bytes`, and `u32::from_be_bytes` for four octets.
pub(super) fn from_be_bytes(b: &[u8]) -> (x: u64)
    requires b@.len() <= 8,
    ensures x == number(b@), number(b@) < power(b@.len()),
{
    let mut x: u64 = 0;
    let mut i: usize = 0;
    proof { reveal_with_fuel(power, 9); }
    assert(b@.take(0).len() == 0);
    while i < b.len()
        invariant i <= b@.len() <= 8, x == number(b@.take(i as int)), x < power(i as nat),
        decreases b@.len() - i,
    {
        let ghost (y, p) = (x as nat, power(i as nat));
        assert(b@.take(i + 1).drop_last() =~= b@.take(i as int));
        proof {
            reveal_with_fuel(power, 9);
            assert(p <= 0x100_0000_0000_0000) by { power_grows(i as nat, 7); assert(power(7) == 0x100_0000_0000_0000) by (compute); }
            assert(y * 256 + 255 < 256 * p) by (nonlinear_arith) requires y < p;
        }
        x = x * 256 + b[i] as u64;
        i += 1;
    }
    assert(b@.take(b@.len() as int) =~= b@);
    x
}

proof fn power_grows(a: nat, b: nat)
    requires a <= b,
    ensures 0 < power(a) <= power(b),
    decreases b,
{
    if a < b { power_grows(a, (b - 1) as nat); } else if a > 0 { power_grows((a - 1) as nat, (a - 1) as nat); }
}

/// `&[]`
pub(super) fn no_aad() -> (a: [u8; 0])
    ensures a@ == Seq::<u8>::empty(),
{
    let a: [u8; 0] = [];
    assert(a@ =~= Seq::<u8>::empty());
    a
}

pub proof fn zeros_are(b: Bytes)
    requires forall|i: int| 0 <= i < b.len() ==> b[i] == 0u8,
    ensures b == zeros(b.len()),
{
    assert(b =~= zeros(b.len()));
}

} // verus!
