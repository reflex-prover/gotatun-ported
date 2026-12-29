//! The array of sessions against the model's map of them.
use vstd::prelude::*;
use crate::protocol::WireGuard::state::{self as model, session_age, too_old, without, State};
use super::host::Rng;
use super::index_table::{Index, Tokens};
use super::session::Session;

verus! {

pub type Ring<R> = Seq<Option<Session<R>>>;

pub open spec fn named<R: Rng>(o: Option<Session<R>>, k: u32) -> bool { o matches Some(x) && x.receiving_index.value == k }

/// The index of the session in a slot.
pub open spec fn index_in<R: Rng>(v: Ring<R>, slot: int) -> Option<u32> { match v[slot] { Some(x) => Some(x.receiving_index.value), None => None } }

pub open spec fn present<R: Rng>(v: Ring<R>, k: u32) -> bool { exists|i: int| 0 <= i < 8 && named(#[trigger] v[i], k) }

pub open spec fn is_one<R: Rng>(x: Session<R>, since: nat, table: Tokens, m: Map<u32, model::Session>) -> bool {
    let k = x.receiving_index.value;
    x.receiving_index.table.id() == table && m.contains_key(k) && x.is(m[k]) && m[k].since == since
}

/// The slots hold the model's sessions `m`, each once; `t` says when each was created.
pub open spec fn held<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>) -> bool {
    &&& v.len() == 8 && t.len() == 8
    &&& forall|i: int| 0 <= i < 8 ==> ((#[trigger] v[i]) matches Some(x) ==> is_one(x, t[i] as nat, table, m))
    &&& forall|k: u32| #[trigger] m.contains_key(k) ==> present(v, k)
    &&& forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && i != j ==> ((#[trigger] v[i]) matches Some(x) ==> !named(#[trigger] v[j], x.receiving_index.value))
}

/// A new session takes the place of what was in the slot.
pub proof fn put<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>, slot: int, x: Session<R>, y: model::Session, now: u128)
    requires
        held(v, t, table, m), 0 <= slot < 8, !m.contains_key(x.receiving_index.value), x.is(y), x.receiving_index.table.id() == table, y.since == now,
    ensures held(v.update(slot, Some(x)), t.update(slot, now), table, without(m, index_in(v, slot)).insert(x.receiving_index.value, y)),
{
    let (k0, gone) = (x.receiving_index.value, index_in(v, slot));
    let (w, u, n) = (v.update(slot, Some(x)), t.update(slot, now), without(m, gone).insert(k0, y));
    assert forall|i: int| 0 <= i < 8 implies ((#[trigger] w[i]) matches Some(z) ==> is_one(z, u[i] as nat, table, n)) by {
        if i != slot {
            assert(w[i] == v[i]);
            if let Some(z) = v[i] {
                assert(is_one(z, t[i] as nat, table, m));
                assert(gone != Some(z.receiving_index.value)) by { if v[slot] is Some { assert(!named(v[slot], z.receiving_index.value)); } }
            }
        }
    }
    assert forall|k: u32| #[trigger] n.contains_key(k) implies present(w, k) by {
        if k == k0 { assert(named(w[slot], k)); } else {
            assert(m.contains_key(k));
            let i = choose|i: int| 0 <= i < 8 && named(#[trigger] v[i], k);
            assert(i != slot);
            assert(named(w[i], k));
        }
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && i != j implies ((#[trigger] w[i]) matches Some(z) ==> !named(#[trigger] w[j], z.receiving_index.value)) by {
        if i != slot && j != slot { assert(w[i] == v[i] && w[j] == v[j]); }
        else if i == slot { if let Some(z) = v[j] { assert(w[j] == v[j]); assert(is_one(z, t[j] as nat, table, m)); } }
        else { if let Some(z) = v[i] { assert(w[i] == v[i]); assert(is_one(z, t[i] as nat, table, m)); } }
    }
}

/// The session in a slot changes, and not its index.
pub proof fn change<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>, slot: int, x: Session<R>, y: model::Session)
    requires
        held(v, t, table, m), 0 <= slot < 8, v[slot] is Some, x.receiving_index.value == v[slot]->0.receiving_index.value,
        x.receiving_index.table.id() == table, x.is(y), y.since == t[slot],
    ensures held(v.update(slot, Some(x)), t, table, m.insert(x.receiving_index.value, y)),
{
    let k0 = x.receiving_index.value;
    let (w, n) = (v.update(slot, Some(x)), m.insert(k0, y));
    assert forall|i: int| 0 <= i < 8 implies ((#[trigger] w[i]) matches Some(z) ==> is_one(z, t[i] as nat, table, n)) by {
        if i != slot {
            assert(w[i] == v[i]);
            if let Some(z) = v[i] { assert(is_one(z, t[i] as nat, table, m)); assert(!named(v[slot], z.receiving_index.value)); }
        }
    }
    assert forall|k: u32| #[trigger] n.contains_key(k) implies present(w, k) by {
        if k == k0 { assert(named(w[slot], k)); } else {
            assert(m.contains_key(k));
            let i = choose|i: int| 0 <= i < 8 && named(#[trigger] v[i], k);
            assert(named(w[i], k));
        }
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && i != j implies ((#[trigger] w[i]) matches Some(z) ==> !named(#[trigger] w[j], z.receiving_index.value)) by {
        assert(v[i] is Some ==> !named(v[j], v[i]->0.receiving_index.value));
        if i != slot { assert(w[i] == v[i]); }
        if j != slot { assert(w[j] == v[j]); }
    }
}

// ---- whose turn it is to go ----

/// How many slots the search for a place has gone through since it was at slot `i`. It goes on at `at`.
pub open spec fn behind(at: int, i: int) -> int { (at - 1 - i) % 8 }

/// The slot that a new session gets: the one at `at`, or the next one if the session in use, in slot `c`, is there.
pub open spec fn slot_after(at: int, c: int) -> int { if at == c { (at + 1) % 8 } else { at } }

/// How far the search has come, once it has gone on by one slot. It begins again at 0 after the greatest number.
pub open spec fn next(n: usize) -> usize { if n == usize::MAX { 0 } else { (n + 1) as usize } }

/// How far it has come when it has found a slot, if the session in use is in slot `current`.
pub open spec fn searched(n: usize, current: usize) -> usize { if n as int % 8 == current as int % 8 { next(next(n)) } else { next(n) } }

/// It went one or two slots on for each of the `made` sessions.
pub open spec fn searches(n: usize, made: nat) -> bool { n <= 2 * made && (2 * made <= usize::MAX ==> made <= n) }

pub proof fn searched_once(n: usize, current: usize, made: nat)
    requires searches(n, made),
    ensures searches(searched(n, current), made + 1),
{
}

pub open spec fn turn_one<R: Rng>(a: Option<Session<R>>, m: Map<u32, model::Session>, d: int, made: nat) -> bool {
    a matches Some(x) ==> m[x.receiving_index.value].nth + (d + 1) / 2 < made
}

/// The search comes to `a` before it comes to `b`.
pub open spec fn turn_two<R: Rng>(a: Option<Session<R>>, b: Option<Session<R>>, m: Map<u32, model::Session>) -> bool {
    a matches Some(x) ==> (b matches Some(y) ==> m[x.receiving_index.value].nth < m[y.receiving_index.value].nth || m[y.receiving_index.value].confirmed)
}

/// The search goes round. It passes over no two slots in a row, so at least every second one that it went through has got a new session since; and
/// what it passes over is in use, so that of two sessions the one that it comes to first is the older one, unless the other is confirmed.
pub open spec fn in_turn<R: Rng>(v: Ring<R>, m: Map<u32, model::Session>, at: int, made: nat) -> bool {
    &&& forall|i: int| 0 <= i < 8 ==> turn_one(#[trigger] v[i], m, behind(at, i), made)
    &&& forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && behind(at, i) > behind(at, j) ==> turn_two(#[trigger] v[i], #[trigger] v[j], m)
}

/// `b` is what is left of `a`: nothing, or the same session, confirmed if it was.
pub open spec fn left<R: Rng>(a: Option<Session<R>>, m: Map<u32, model::Session>, b: Option<Session<R>>, n: Map<u32, model::Session>) -> bool {
    b matches Some(y) ==> (a matches Some(x) && {
        let k = x.receiving_index.value;
        y.receiving_index.value == k && n[k].nth == m[k].nth && (m[k].confirmed ==> n[k].confirmed)
    })
}

/// Where no session is made, the turn stays.
#[verifier::spinoff_prover]
pub proof fn turn_kept<R: Rng>(v: Ring<R>, m: Map<u32, model::Session>, w: Ring<R>, n: Map<u32, model::Session>, at: int, made: nat)
    requires in_turn(v, m, at, made), forall|i: int| 0 <= i < 8 ==> left(v[i], m, #[trigger] w[i], n),
    ensures in_turn(w, n, at, made),
{
    assert forall|i: int| 0 <= i < 8 implies turn_one(#[trigger] w[i], n, behind(at, i), made) by {
        assert(left(v[i], m, w[i], n) && turn_one(v[i], m, behind(at, i), made));
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && behind(at, i) > behind(at, j) implies turn_two(#[trigger] w[i], #[trigger] w[j], n) by {
        assert(left(v[i], m, w[i], n) && left(v[j], m, w[j], n) && turn_two(v[i], v[j], m));
    }
}

/// The session whose turn it is may go.
#[verifier::spinoff_prover]
pub proof fn turn_room<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>, at: int, made: nat, c: int)
    requires
        held(v, t, table, m), in_turn(v, m, at, made), 0 <= at < 8, 0 <= c < 8, v[c] matches Some(z) ==> m[z.receiving_index.value].confirmed,
    ensures
        index_in(v, slot_after(at, c)) matches Some(k) ==> m.contains_key(k) && m[k].nth + model::recent() < made
            && forall|j: u32| #[trigger] m.contains_key(j) && m[j].nth < m[k].nth ==> m[j].confirmed,
{
    let slot = slot_after(at, c);
    if let Some(x) = v[slot] {
        let k = x.receiving_index.value;
        assert(is_one(x, t[slot] as nat, table, m));
        assert(turn_one(v[slot], m, behind(at, slot), made));
        assert forall|j: u32| #[trigger] m.contains_key(j) && m[j].nth < m[k].nth implies m[j].confirmed by {
            assert(present(v, j));
            let i = choose|i: int| 0 <= i < 8 && named(#[trigger] v[i], j);
            if i != c && i != slot { assert(turn_two(v[slot], v[i], m)); }
        }
    }
}

/// The search goes on after the slot `n` that it found: that one is the last, and the others are one or two further back.
proof fn behind_next(at: int, c: int, n: int, i: int)
    requires 0 <= at < 8, 0 <= c < 8, 0 <= i < 8, n == slot_after(at, c),
    ensures
        0 <= n < 8, i == n ==> behind((n + 1) % 8, i) == 0,
        i != n ==> behind((n + 1) % 8, i) == if at != c { behind(at, i) + 1 } else if i == c { 1 } else { behind(at, i) + 2 },
        0 <= behind(at, i),
{
}

/// A new session took the place of what was in the slot, and the search goes on after it.
#[verifier::spinoff_prover]
pub proof fn turn_put<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>, at: int, made: nat, c: int, n: int, x: Session<R>, y: model::Session)
    requires
        held(v, t, table, m), in_turn(v, m, at, made), 0 <= at < 8, 0 <= c < 8, v[c] matches Some(z) ==> m[z.receiving_index.value].confirmed,
        !m.contains_key(x.receiving_index.value), y.nth == made, n == slot_after(at, c),
    ensures in_turn(v.update(n, Some(x)), without(m, index_in(v, n)).insert(x.receiving_index.value, y), (n + 1) % 8, made + 1),
{
    hide(behind);
    let k0 = x.receiving_index.value;
    let (w, u, on) = (v.update(n, Some(x)), without(m, index_in(v, n)).insert(k0, y), (n + 1) % 8);
    behind_next(at, c, n, 0);
    // what the other slots hold is as it was
    assert forall|i: int| 0 <= i < 8 && i != n implies #[trigger] w[i] == v[i] && (v[i] matches Some(z) ==> u[z.receiving_index.value] == m[z.receiving_index.value]) by {
        if let Some(z) = v[i] {
            assert(is_one(z, t[i] as nat, table, m));
            if v[n] is Some { assert(!named(v[n], z.receiving_index.value)); }
        }
    }
    assert forall|i: int| 0 <= i < 8 implies turn_one(#[trigger] w[i], u, behind(on, i), made + 1) by {
        behind_next(at, c, n, i);
        if i != n { assert(turn_one(v[i], m, behind(at, i), made)); }
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && behind(on, i) > behind(on, j) implies turn_two(#[trigger] w[i], #[trigger] w[j], u) by {
        behind_next(at, c, n, i);
        behind_next(at, c, n, j);
        assert(turn_one(v[i], m, behind(at, i), made));
        if j != n && (at != c || j != c) { assert(turn_two(v[i], v[j], m)); }
    }
}

pub open spec fn vacant<R: Rng>(v: Ring<R>) -> bool { v.len() == 8 && forall|i: int| 0 <= i < 8 ==> (#[trigger] v[i]) is None }

pub proof fn none<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens)
    requires vacant(v), t.len() == 8,
    ensures held(v, t, table, Map::<u32, model::Session>::empty()),
{
}

pub proof fn none_left<R: Rng>(v: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>)
    requires held(v, t, table, m), m == Map::<u32, model::Session>::empty(),
    ensures vacant(v),
{
    assert forall|i: int| 0 <= i < 8 implies (#[trigger] v[i]) is None by { if let Some(x) = v[i] { assert(is_one(x, t[i] as nat, table, m)); } }
}

/// A slot after the timers: empty if it was too old.
pub open spec fn aged<R: Rng>(a: Option<Session<R>>, t: u128, b: Option<Session<R>>, u: u128, now: u128) -> bool {
    if now - t > session_age() { b is None && u == now } else { b == a && u == t }
}

pub proof fn dropped<R: Rng>(v: Ring<R>, t: Seq<u128>, w: Ring<R>, u: Seq<u128>, table: Tokens, s: State, now: u128)
    requires
        held(v, t, table, s.sessions), w.len() == 8, u.len() == 8, forall|i: int| 0 <= i < 8 ==> aged(v[i], t[i], #[trigger] w[i], u[i], now),
    ensures held(w, u, table, model::drop_old(s, now as nat).sessions),
{
    let (m, n) = (s.sessions, model::drop_old(s, now as nat).sessions);
    assert forall|i: int| 0 <= i < 8 implies ((#[trigger] w[i]) matches Some(z) ==> is_one(z, u[i] as nat, table, n)) by {
        assert(aged(v[i], t[i], w[i], u[i], now));
        if let Some(z) = w[i] { assert(is_one(z, t[i] as nat, table, m)); }
    }
    assert forall|k: u32| #[trigger] n.contains_key(k) implies present(w, k) by {
        assert(m.contains_key(k) && !too_old(now as nat, m[k]));
        let i = choose|i: int| 0 <= i < 8 && named(#[trigger] v[i], k);
        assert(is_one(v[i]->0, t[i] as nat, table, m));
        assert(aged(v[i], t[i], w[i], u[i], now));
        assert(named(w[i], k));
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && i != j implies ((#[trigger] w[i]) matches Some(z) ==> !named(#[trigger] w[j], z.receiving_index.value)) by {
        assert(aged(v[i], t[i], w[i], u[i], now) && aged(v[j], t[j], w[j], u[j], now));
        assert(v[i] is Some ==> !named(v[j], v[i]->0.receiving_index.value));
    }
}

/// The same but for who holds the tokens.
pub open spec fn alike<R: Rng>(a: Option<Session<R>>, b: Option<Session<R>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => y == (Session { receiving_index: y.receiving_index, ..x }) && y.receiving_index.value == x.receiving_index.value
            && y.receiving_index.table == x.receiving_index.table && (x.receiving_index.wf() ==> y.receiving_index.wf()),
        _ => false,
    }
}

pub proof fn same_ring<R: Rng>(v: Ring<R>, w: Ring<R>, t: Seq<u128>, table: Tokens, m: Map<u32, model::Session>, c: int)
    requires held(v, t, table, m), w.len() == 8, forall|i: int| 0 <= i < 8 ==> alike(v[i], #[trigger] w[i]), 0 <= c < 8,
    ensures held(w, t, table, m), index_in(w, c) == index_in(v, c), forall|i: int| 0 <= i < 8 ==> index_in(w, i) == #[trigger] index_in(v, i),
{
    assert forall|i: int| 0 <= i < 8 implies ((#[trigger] w[i]) matches Some(x) ==> is_one(x, t[i] as nat, table, m)) by {
        assert(alike(v[i], w[i]));
        if let Some(x) = v[i] { assert(is_one(x, t[i] as nat, table, m)); }
    }
    assert forall|k: u32| #[trigger] m.contains_key(k) implies present(w, k) by {
        let i = choose|i: int| 0 <= i < 8 && named(#[trigger] v[i], k);
        assert(alike(v[i], w[i]));
        assert(named(w[i], k));
    }
    assert forall|i: int, j: int| 0 <= i < 8 && 0 <= j < 8 && i != j implies ((#[trigger] w[i]) matches Some(x) ==> !named(#[trigger] w[j], x.receiving_index.value)) by {
        assert(alike(v[i], w[i]) && alike(v[j], w[j]));
        assert(v[i] is Some ==> !named(v[j], v[i]->0.receiving_index.value));
    }
}

/// An index in hand is that of no session in the ring.
// [port, T11]
pub(super) fn fresh<R: Rng>(index: &mut Index<R>, sessions: &[Option<Session<R>>; 8])
    requires
        old(index).wf(),
        forall|i: int| 0 <= i < 8 ==> ((#[trigger] sessions@[i]) matches Some(x) ==> x.receiving_index.wf() && x.receiving_index.table.id() == old(index).table.id()),
    ensures index.wf(), *index == *old(index), !present(sessions@, index.value),
{
    for i in 0..8
        invariant
            index.wf(), *index == *old(index),
            forall|j: int| 0 <= j < 8 ==> ((#[trigger] sessions@[j]) matches Some(x) ==> x.receiving_index.wf() && x.receiving_index.table.id() == old(index).table.id()),
            forall|j: int| 0 <= j < i ==> !named(#[trigger] sessions@[j], index.value),
    {
        if let Some(x) = &sessions[i] { index.differs(&x.receiving_index); }
    }
}

} // verus!
