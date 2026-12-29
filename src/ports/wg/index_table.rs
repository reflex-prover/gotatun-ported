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
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap};
use vstd::set_lib::set_int_range;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::resource::Loc;
use vstd::rwlock::RwLockPredicate;
use vstd::std_specs::hash::hash_set_wf;
use super::host::Rng;
use super::lock::{Mutex, Turn};

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms;

/// The numbers of the generator that one tunnel took for its indices, in order: each with its place in what the generator gave.
// [port, T11]
pub type Page = GhostPointsTo<int, Seq<(nat, u32)>>;

/// What the lock guards: the generator, the indices in use, and one ownership token for each of them. `book` has the pages of all tunnels.
// [port, T6] [port, T11] [port, T14]
pub struct Table<R: Rng> {
    pub rng: R,
    pub used: HashSet<u32>,
    pub tokens: Tracked<GhostSetAuth<u32>>,
    pub book: Tracked<GhostMapAuth<int, Seq<(nat, u32)>>>,
    pub observed: Tracked<GhostVarAuth<Seq<u32>>>,
}

/// The caller's half of the last observation made under the lock.
// [port, T11]
pub type Receipt = GhostVar<Seq<u32>>;

/// Which table it is: where its tokens and its book are, what its generator had given before it was made, and how many pages the book has.
// [port, T11]
pub struct Tokens { pub used: Loc, pub book: Loc, pub observation: Loc, pub before: Seq<u32>, pub pages: nat }

/// The number `v` was taken for an index, at the place `n` or before it.
pub open spec fn was_taken(b: Map<int, Seq<(nat, u32)>>, n: nat, v: u32) -> bool {
    exists|p: int, i: int| b.contains_key(p) && 0 <= i < b[p].len() && (#[trigger] b[p][i]).0 <= n && b[p][i].1 == v
}

/// The book is true of what the generator gave, `rolled`: it has every number that was taken for an index, and a number was passed over only
/// if it had been taken before.
pub open spec fn book_right(id: Tokens, rolled: Seq<u32>, b: Map<int, Seq<(nat, u32)>>, used: Set<u32>) -> bool {
    &&& id.before.len() <= rolled.len() && rolled.take(id.before.len() as int) == id.before
    &&& forall|p: int| #[trigger] b.contains_key(p) <==> 0 <= p < id.pages
    &&& forall|p: int, i: int| 0 <= p < id.pages && 0 <= i < b[p].len() ==> id.before.len() <= (#[trigger] b[p][i]).0 < rolled.len() && rolled[b[p][i].0 as int] == b[p][i].1
    &&& forall|p: int, i: int, q: int, l: int| 0 <= p < id.pages && 0 <= i < b[p].len() && 0 <= q < id.pages && 0 <= l < b[q].len() && (p != q || i != l)
        ==> (#[trigger] b[p][i]).0 != (#[trigger] b[q][l]).0
    &&& forall|p: int, i: int, l: int| 0 <= p < id.pages && 0 <= i < l < b[p].len() ==> (#[trigger] b[p][i]).0 < (#[trigger] b[p][l]).0
    &&& forall|n: int| id.before.len() <= n < rolled.len() ==> was_taken(b, n as nat, #[trigger] rolled[n])
    &&& forall|v: u32| #[trigger] used.contains(v) ==> was_taken(b, rolled.len(), v)
}

/// A page with one number more, `v`.
pub open spec fn drew(a: Page, b: Page, v: u32) -> bool {
    &&& b.id() == a.id() && b.key() == a.key()
    &&& b.value().len() == a.value().len() + 1 && b.value().drop_last() == a.value() && b.value().last().1 == v
}

pub open spec fn blank(pages: nat) -> Map<int, Seq<(nat, u32)>> { Map::new(set_int_range(0, pages as int), |p: int| Seq::<(nat, u32)>::empty()) }

impl Tokens {
    /// During a search the generator may have passed collisions without allocating yet.
    pub open spec fn searching<R: Rng>(self, t: Table<R>) -> bool {
        &&& t.tokens@.id() == self.used && t.tokens@@ == t.used@ && hash_set_wf(&t.used)
        &&& t.book@.id() == self.book && book_right(self, t.rng.rolled(), t.book@@, t.used@)
        &&& t.observed@.id() == self.observation && t.observed@@.len() <= t.rng.rolled().len()
    }
}

impl<R: Rng> RwLockPredicate<Table<R>> for Tokens {
    /// At unlock the observation is still exact unless a later allocation appears on a page.
    open spec fn inv(self, t: Table<R>) -> bool {
        &&& self.searching(t)
        &&& t.rng.rolled() == t.observed@@ || exists|p: int, i: int| 0 <= p < self.pages
            && 0 <= i < t.book@@[p].len() && (#[trigger] t.book@@[p][i]).0 >= t.observed@@.len()
    }
}

/// A table of unique session IDs.
///
/// All peers share a single `IndexTable` to ensure no two sessions use the same index.
/// Internal paths release reservations explicitly. External Rust drops do not deregister an index (T7).
pub struct IndexTable<R: Rng>(pub Arc<Mutex<Table<R>, Tokens>>); // [port, T6]

/// A 32-bit index that locally represents the other peer, analogous to IPsec's "SPI".
///
/// A session index is derived from [`IndexTable::new_index`].
///
/// See section 5.4 of the [whitepaper](https://www.wireguard.com/papers/wireguard.pdf).
// [port, T7] [port, T11] [port, T14]
pub struct Index<R: Rng> {
    pub value: u32,
    pub table: IndexTable<R>,
    /// Nobody else has this index: there is one token of it.
    pub token: Tracked<GhostSingleton<u32>>,
}

impl<R: Rng> IndexTable<R> {
    pub open spec fn id(&self) -> Tokens { self.0.pred() }
}

impl<R: Rng> IndexTable<R> {
    /// Generate a random `u32` not already in the table.
    ///
    /// The returned [`Index`] reserves the entry. A caller dropping it leaves the reservation in the table.
    // vstd's lock; the loop ends by the generator's contract; a table with all 2^32 indices stops the program
    // [port, T6] [port, T9] [port, T11] [port, T17]
    pub fn new_index(&self, Tracked(turn): Tracked<&mut Turn>, Tracked(page): Tracked<&mut Page>) -> (r: Index<R>)
        requires !old(turn).holds(), old(page).id() == self.id().book,
        ensures r.wf(), r.table.id() == self.id(), *turn == *old(turn), drew(*old(page), *page, r.value),
    {
        let (mut g, lock) = self.0.lock(Tracked(turn));
        if g.used.len() as u64 >= 0x1_0000_0000 {
            R::exhausted(&g.used);
        }
        // Find a free index by guessing. See the rationale here:
        // https://github.com/torvalds/linux/blob/e81dd54f62c753dd423d1a9b62481a1c599fb975/drivers/net/wireguard/peerlookup.c#L95-L117
        // Even if the table contained 2^31 entries, you'd usually only need 1-2 attempts.
        loop
            invariant
                self.id().searching(g), g.used@.len() < 0x1_0000_0000, lock.pred() == self.id(), turn.holds(), !old(turn).holds(),
                *page == *old(page), page.id() == self.id().book,
            decreases g.rng.misses(g.used@),
        {
            let ghost numbers = g.rng.rolled();
            let idx = Self::next_id(&mut g.rng);
            let ghost before = g.used@;
            if g.used.insert(idx) {
                let tracked token = g.tokens.borrow_mut().insert(idx);
                proof {
                    page.agree(g.book.borrow());
                    let b = g.book@@;
                    let more = page.value().push((numbers.len(), idx));
                    page.update(g.book.borrow_mut(), more);
                    assert(g.book@@ =~= b.insert(page.key(), more));
                    assert(more.drop_last() =~= old(page).value());
                    assert(g.book@@[page.key()][b[page.key()].len() as int].0 == numbers.len());
                    number_taken(self.id(), numbers, b, before, page.key(), idx);
                }
                lock.unlock(g, Tracked(turn));
                proof { Turn::two(*turn, *old(turn)); }
                return Index {
                    value: idx,
                    table: Self(Arc::clone(&self.0)),
                    token: Tracked(token),
                };
            }
            assert(g.used@ =~= before);
            proof { number_passed(self.id(), numbers, g.book@@, before, idx); }
        }
    }

    /// Naively generate the next session ID. This index is not guaranteed to be locally unique.
    // [port, T11] [port, T14]
    pub fn next_id(rng: &mut R) -> (v: u32)
        ensures
            rng.rolled() == old(rng).rolled().push(v),
            forall|taken: Set<u32>| #![trigger rng.misses(taken)] taken.len() < 0x1_0000_0000 && taken.contains(v) ==> rng.misses(taken) < old(rng).misses(taken),
    {
        rng.next_u32()
    }

    /// Create a new [`IndexTable`] using the given [`Rng`].
    // [port, T6] [port, T11]
    pub fn from_rng(rng: R, Ghost(pages): Ghost<nat>) -> (r: (IndexTable<R>, Tracked<GhostSubmap<int, Seq<(nat, u32)>>>, Tracked<Receipt>))
        ensures r.0.id().before == rng.rolled(), r.0.id().pages == pages, r.1@.id() == r.0.id().book, r.1@@ == blank(pages),
            r.2@.id() == r.0.id().observation, r.2@@ == rng.rolled(),
    {
        let tracked (tokens, none) = GhostSetAuth::<u32>::new(Set::empty());
        let tracked (book, all) = GhostMapAuth::<int, Seq<(nat, u32)>>::new(blank(pages));
        let tracked (observed, receipt) = GhostVarAuth::<Seq<u32>>::new(rng.rolled());
        let ghost id = Tokens { used: tokens.id(), book: book.id(), observation: observed.id(), before: rng.rolled(), pages };
        let t = Table { rng, used: HashSet::new(), tokens: Tracked(tokens), book: Tracked(book), observed: Tracked(observed) };
        assert(t.tokens@@ =~= t.used@);
        assert(id.before.take(id.before.len() as int) =~= id.before);
        (IndexTable(Arc::new(Mutex::new(t, Ghost(id)))), Tracked(all), Tracked(receipt))
    }

    /// Remove an index from the table, making it available for reuse.
    // [port, T6] [port, T11]
    fn free_index(&self, index: u32, token: Tracked<GhostSingleton<u32>>, Tracked(turn): Tracked<&mut Turn>)
        requires token@@ == index, token@.id() == self.id().used, !old(turn).holds(),
        ensures *turn == *old(turn),
    {
        let (mut g, lock) = self.0.lock(Tracked(turn));
        g.used.remove(&index);
        assert(book_right(self.id(), g.rng.rolled(), g.book@@, g.used@));
        proof { g.tokens.borrow_mut().delete_singleton(token.get()); }
        lock.unlock(g, Tracked(turn));
        proof { Turn::two(*turn, *old(turn)); }
    }

    /// Check if an index is already in the table. It is, if somebody has it.
    // [port, T6] [port, T11]
    pub fn in_use(&self, value: u32, Tracked(held): Tracked<Option<&GhostSingleton<u32>>>, Tracked(turn): Tracked<&mut Turn>) -> (r: bool)
        requires !old(turn).holds(), held matches Some(x) ==> x.id() == self.id().used && x@ == value,
        ensures held is Some ==> r, *turn == *old(turn),
    {
        let (g, lock) = self.0.lock(Tracked(turn));
        let r = g.used.contains(&value);
        proof { if let Some(x) = held { x.agree(g.tokens.borrow()); } }
        lock.unlock(g, Tracked(turn));
        proof { Turn::two(*turn, *old(turn)); }
        r
    }
}

/// The generator gave `v`, and somebody had it.
proof fn number_passed(id: Tokens, a: Seq<u32>, b: Map<int, Seq<(nat, u32)>>, used: Set<u32>, v: u32)
    requires book_right(id, a, b, used), used.contains(v),
    ensures book_right(id, a.push(v), b, used),
{
    let c = a.push(v);
    assert(c.take(id.before.len() as int) =~= a.take(id.before.len() as int));
    assert forall|n: int| id.before.len() <= n < c.len() implies was_taken(b, n as nat, #[trigger] c[n]) by { if n < a.len() { assert(c[n] == a[n]); } }
    assert forall|w: u32| #[trigger] used.contains(w) implies was_taken(b, c.len(), w) by { still_taken(b, b, a.len(), c.len(), w); }
}

/// The generator gave `v`, and tunnel `p` took it.
#[verifier::spinoff_prover]
proof fn number_taken(id: Tokens, a: Seq<u32>, b: Map<int, Seq<(nat, u32)>>, used: Set<u32>, p: int, v: u32)
    requires book_right(id, a, b, used), b.contains_key(p),
    ensures book_right(id, a.push(v), b.insert(p, b[p].push((a.len(), v))), used.insert(v)),
{
    let (c, k) = (a.push(v), b[p].len() as int);
    let d = b.insert(p, b[p].push((a.len(), v)));
    assert(c.take(id.before.len() as int) =~= a.take(id.before.len() as int));
    assert forall|q: int, i: int| 0 <= q < id.pages && 0 <= i < d[q].len() implies id.before.len() <= (#[trigger] d[q][i]).0 < c.len() && c[d[q][i].0 as int] == d[q][i].1 by {
        if q != p || i != k { assert(d[q][i] == b[q][i]); }
    }
    assert forall|q: int, i: int, r: int, l: int| 0 <= q < id.pages && 0 <= i < d[q].len() && 0 <= r < id.pages && 0 <= l < d[r].len() && (q != r || i != l)
        implies (#[trigger] d[q][i]).0 != (#[trigger] d[r][l]).0 by {
        if q != p || i != k { assert(d[q][i] == b[q][i]); }
        if r != p || l != k { assert(d[r][l] == b[r][l]); }
    }
    assert forall|q: int, i: int, l: int| 0 <= q < id.pages && 0 <= i < l < d[q].len() implies (#[trigger] d[q][i]).0 < (#[trigger] d[q][l]).0 by {
        assert(d[q][i] == b[q][i]);
        if q != p || l != k { assert(d[q][l] == b[q][l]); }
    }
    assert(d[p][k] == (a.len(), v));
    assert forall|n: int| id.before.len() <= n < c.len() implies was_taken(d, n as nat, #[trigger] c[n]) by {
        if n < a.len() { assert(c[n] == a[n]); still_taken(b, d, n as nat, n as nat, a[n]); }
    }
    assert forall|w: u32| #[trigger] used.insert(v).contains(w) implies was_taken(d, c.len(), w) by { if w != v { still_taken(b, d, a.len(), c.len(), w); } }
}

proof fn still_taken(b: Map<int, Seq<(nat, u32)>>, d: Map<int, Seq<(nat, u32)>>, n: nat, m: nat, v: u32)
    requires
        was_taken(b, n, v), n <= m, forall|p: int| #[trigger] b.contains_key(p) ==> d.contains_key(p) && b[p].len() <= d[p].len(),
        forall|p: int, i: int| b.contains_key(p) && 0 <= i < b[p].len() ==> #[trigger] b[p][i] == d[p][i],
    ensures was_taken(d, m, v),
{
    let (p, i) = choose|p: int, i: int| b.contains_key(p) && 0 <= i < b[p].len() && (#[trigger] b[p][i]).0 <= n && b[p][i].1 == v;
    assert(d[p][i] == b[p][i]);
}

impl<R: Rng> IndexTable<R> {
    // [port, T5] `Clone`
    pub fn clone(&self) -> (t: Self)
        ensures t.id() == self.id(),
    {
        Self(Arc::clone(&self.0))
    }
}

impl<R: Rng> Index<R> {
    pub open spec fn wf(&self) -> bool {
        self.token@@ == self.value && self.token@.id() == self.table.id().used
    }

    /// The raw `u32` index value.
    // [port, T11] [port, T14]
    pub fn value(&self) -> (v: u32)
        ensures v == self.value,
    {
        self.value
    }

    /// Explicit release inside the port. There is no automatic release for a caller dropping an owner.
    // [port, T7]
    pub(super) fn free(self, Tracked(turn): Tracked<&mut Turn>)
        requires self.wf(), !old(turn).holds(),
        ensures *turn == *old(turn),
    {
        self.table.free_index(self.value, self.token, Tracked(turn));
    }

    /// Two indices of one table differ, whoever holds them.
    // [port, T11]
    pub(super) fn differs(&mut self, other: &Index<R>)
        requires old(self).wf(), other.wf(), old(self).table.id() == other.table.id(),
        ensures self.wf(), *self == *old(self), self.value != other.value,
    {
        // Borrow the token mutably only in the contradictory case. On return even the token is unchanged.
        proof {
            if self.value == other.value { self.token.borrow_mut().disjoint(other.token.borrow()); }
        }
    }
}

} // verus!
