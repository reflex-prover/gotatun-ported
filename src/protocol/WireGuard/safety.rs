//! What every run guarantees, whatever the network delivers and whenever the caller calls.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::is_behavior;
use super::crypto::*;
use super::messages::*;
use super::state::*;

verus! {

/// Local confirmation for session `nth` by initiation or accepted transport data.
pub open spec fn shown(past: Seq<Fact>, nth: nat) -> bool { exists|k: int| 0 <= k < past.len() && shows(#[trigger] past[k], nth) }
pub open spec fn shows(f: Fact, nth: nat) -> bool {
    match f { Fact::Made { nth: n, index, ours } => n == nth && ours, Fact::Took { nth: n, counter, age } => n == nth, _ => false }
}

pub open spec fn exists_before(past: Seq<Fact>, nth: nat) -> bool { exists|k: int| 0 <= k < past.len() && makes(#[trigger] past[k], nth) }
pub open spec fn makes(f: Fact, nth: nat) -> bool { f matches Fact::Made { nth: n, index, ours } && n == nth }

/// `f` may follow what happened `before`:
pub open spec fn fits(before: Seq<Fact>, f: Fact) -> bool {
    match f {
        // each session is a new one;
        Fact::Made { nth, index, ours } => forall|k: int| 0 <= k < before.len() ==> ((#[trigger] before[k]) matches Fact::Made { nth: n, index: _, ours: _ } ==> n < nth),
        // the send counter strictly increases, stays below Reject-After-Messages, and is used only when the peer has shown that it has
        // the keys, and while the session is not older than Reject-After-Time;
        Fact::Sent { nth, counter, age } => {
            &&& counter < message_limit() && age <= session_age() && shown(before, nth) && exists_before(before, nth)
            &&& forall|k: int| 0 <= k < before.len() ==> ((#[trigger] before[k]) matches Fact::Sent { nth: n, counter: c, age: _ } ==> n == nth ==> c < counter)
        },
        // no receive counter is accepted twice, or at or above the limit;
        Fact::Took { nth, counter, age } => {
            &&& counter < message_limit() && age <= session_age() && exists_before(before, nth)
            &&& forall|k: int| 0 <= k < before.len() ==> ((#[trigger] before[k]) matches Fact::Took { nth: n, counter: c, age: _ } ==> n == nth ==> c != counter)
        },
        // the times that we stamp never go back;
        Fact::Offered { at } => forall|k: int| 0 <= k < before.len() ==> ((#[trigger] before[k]) matches Fact::Offered { at: a } ==> a <= at),
        // the timestamps accepted strictly increase.
        Fact::Accepted { stamp } => forall|k: int| 0 <= k < before.len() ==> ((#[trigger] before[k]) matches Fact::Accepted { stamp: t } ==> t < stamp),
    }
}

pub open spec fn good(past: Seq<Fact>) -> bool { forall|j: int| 0 <= j < past.len() ==> fits(past.take(j), #[trigger] past[j]) }

/// No index names two things of ours.
pub open spec fn indices_unique(s: State) -> bool { forall|i: u32| !(#[trigger] s.sessions.contains_key(i) && s.pending.contains_key(i)) }

/// When the host has run the timers, no session is older than Reject-After-Time.
pub open spec fn young(s: State) -> bool {
    forall|i: u32| #[trigger] s.sessions.contains_key(i) ==> s.sessions[i].since <= s.clock && s.clock - s.sessions[i].since <= session_age()
}

pub open spec fn holds(s: State) -> bool { good(s.past) && indices_unique(s) && young(s) }

// ---- the invariant ----

/// What the history says of a session that is still there.
pub open spec fn told(past: Seq<Fact>, x: Session) -> bool {
    &&& exists_before(past, x.nth)
    &&& x.confirmed ==> shown(past, x.nth)
    &&& forall|k: int| 0 <= k < past.len() ==> match #[trigger] past[k] {
        Fact::Sent { nth, counter, age } => nth == x.nth ==> counter < x.sent,
        Fact::Took { nth, counter, age } => nth == x.nth ==> x.got.contains(counter),
        _ => true,
    }
}

pub open spec fn session_ok(s: State, x: Session) -> bool {
    &&& x.nth < s.made && x.since <= s.clock && s.clock - x.since <= session_age()
    &&& x.sent <= message_limit() && x.next <= message_limit()
    &&& forall|c: nat| #[trigger] x.got.contains(c) ==> c < x.next
    &&& told(s.past, x)
}

pub open spec fn inv(s: State) -> bool {
    &&& good(s.past) && indices_unique(s)
    &&& forall|i: u32| #[trigger] s.sessions.contains_key(i) ==> session_ok(s, s.sessions[i])
    &&& forall|i: u32, j: u32| s.sessions.contains_key(i) && s.sessions.contains_key(j) && i != j ==> #[trigger] s.sessions[i].nth != #[trigger] s.sessions[j].nth
    &&& s.current matches Some(i) ==> s.sessions.contains_key(i) && s.sessions[i].confirmed
    &&& s.trying matches Some(i) ==> s.pending.contains_key(i)
    &&& s.gave_up ==> s.sessions == Map::<u32, Session>::empty() && s.pending == Map::<u32, Pending>::empty()
    &&& s.established <= s.clock && s.began <= s.clock && s.cookie_at <= s.clock && s.waiting.len() <= room()
    &&& s.open ==> s.steady <= s.zero <= s.seen && s.id.public == public_of(s.id.secret)
    &&& forall|k: int| 0 <= k < s.past.len() ==> remembered(s, #[trigger] s.past[k])
    &&& !s.open ==> s == initial()
}

pub open spec fn remembered(s: State, f: Fact) -> bool {
    match f {
        Fact::Made { nth, index, ours } => nth < s.made,
        Fact::Sent { nth, counter, age } => nth < s.made,
        Fact::Took { nth, counter, age } => nth < s.made,
        Fact::Offered { at } => at <= date(s, s.seen),
        Fact::Accepted { stamp } => stamp <= s.latest,
    }
}

pub proof fn inv_holds(s: State)
    requires inv(s),
    ensures holds(s),
{
}

// ---- one more fact ----

proof fn good_push(past: Seq<Fact>, f: Fact)
    requires good(past), fits(past, f),
    ensures good(past.push(f)),
{
    let p = past.push(f);
    assert forall|j: int| 0 <= j < p.len() implies fits(p.take(j), #[trigger] p[j]) by {
        if j < past.len() {
            assert(p.take(j) =~= past.take(j));
            assert(p[j] == past[j]);
        } else {
            assert(p.take(j) =~= past);
        }
    }
}

proof fn shown_push(past: Seq<Fact>, f: Fact, n: nat)
    ensures
        shown(past, n) ==> shown(past.push(f), n), exists_before(past, n) ==> exists_before(past.push(f), n),
        shows(f, n) ==> shown(past.push(f), n), makes(f, n) ==> exists_before(past.push(f), n),
{
    let p = past.push(f);
    if shown(past, n) { let k = choose|k: int| 0 <= k < past.len() && shows(#[trigger] past[k], n); assert(p[k] == past[k]); }
    if exists_before(past, n) { let k = choose|k: int| 0 <= k < past.len() && makes(#[trigger] past[k], n); assert(p[k] == past[k]); }
    assert(p[past.len() as int] == f);
}

/// A fact about another session, or about none, leaves what is told of `x`.
proof fn told_push(past: Seq<Fact>, f: Fact, x: Session)
    requires
        told(past, x),
        f matches Fact::Sent { nth, counter, age } ==> nth == x.nth ==> counter < x.sent,
        f matches Fact::Took { nth, counter, age } ==> nth == x.nth ==> x.got.contains(counter),
    ensures told(past.push(f), x),
{
    shown_push(past, f, x.nth);
    let p = past.push(f);
    assert forall|k: int| 0 <= k < p.len() implies match #[trigger] p[k] {
        Fact::Sent { nth, counter, age } => nth == x.nth ==> counter < x.sent,
        Fact::Took { nth, counter, age } => nth == x.nth ==> x.got.contains(counter),
        _ => true,
    } by { if k < past.len() { assert(p[k] == past[k]); } }
}

/// What is told of a session that is not one of those made: nothing.
proof fn told_new(s: State, f: Fact, x: Session)
    requires inv(s), f == (Fact::Made { nth: s.made, index: f->Made_index, ours: x.confirmed }), x.nth == s.made,
    ensures told(s.past.push(f), x),
{
    shown_push(s.past, f, x.nth);
    let p = s.past.push(f);
    assert forall|k: int| 0 <= k < p.len() implies match #[trigger] p[k] {
        Fact::Sent { nth, counter, age } => nth == x.nth ==> counter < x.sent,
        Fact::Took { nth, counter, age } => nth == x.nth ==> x.got.contains(counter),
        _ => true,
    } by { if k < s.past.len() { assert(p[k] == s.past[k]); assert(remembered(s, s.past[k])); } }
}

proof fn initial_inv()
    ensures inv(initial()),
{
}

// ---- the actions ----

proof fn step_quiet(s: State, e: Event)
    requires
        inv(s), can(s, e),
        e is Open || e is Clock || e is Restart || e is Cookie || e is Refuse || e is Wait || e is Reset || e is SetKey || e is SetPsk,
    ensures inv(advance(s, e)),
{
    let t = advance(s, e);
    assert forall|k: int| 0 <= k < t.past.len() implies remembered(t, #[trigger] t.past[k]) by { assert(remembered(s, s.past[k])); }
    assert forall|i: u32| #[trigger] t.sessions.contains_key(i) implies session_ok(t, t.sessions[i]) by {
        assert(s.sessions.contains_key(i) && t.sessions[i] == s.sessions[i]);
        assert(session_ok(s, s.sessions[i]));
    }
    if let Event::Clock { reading } = e {
        if s.gave_up { assert(t.sessions =~= Map::<u32, Session>::empty()); }
    }
}

proof fn step_initiate(s: State, e: Event)
    requires inv(s), can(s, e), e is Initiate,
    ensures inv(advance(s, e)),
{
    let t = advance(s, e);
    if let Event::Initiate { index, secret, reading, lost } = e {
        let f = Fact::Offered { at: date(s, reading) };
        assert forall|k: int| 0 <= k < s.past.len() implies remembered(t, #[trigger] s.past[k]) by { assert(remembered(s, s.past[k])); }
        assert forall|k: int| 0 <= k < t.past.len() implies remembered(t, #[trigger] t.past[k]) by {
            if k < s.past.len() { assert(t.past[k] == s.past[k]); }
        }
        assert(fits(s.past, f)) by {
            assert forall|k: int| 0 <= k < s.past.len() implies ((#[trigger] s.past[k]) matches Fact::Offered { at: a } ==> a <= date(s, reading)) by {
                assert(remembered(s, s.past[k]));
            }
        }
        good_push(s.past, f);
        assert forall|i: u32| #[trigger] t.sessions.contains_key(i) implies session_ok(t, t.sessions[i]) by {
            assert(session_ok(s, s.sessions[i]));
            told_push(s.past, f, s.sessions[i]);
        }
        assert(t.trying == Some(index) && t.pending.contains_key(index));
    }
}

/// A session is created: `f` tells of it, after `before`.
proof fn step_respond(s: State, e: Event)
    requires inv(s), can(s, e), e is Respond,
    ensures inv(advance(s, e)),
{
    let t = advance(s, e);
    if let Event::Respond { m, index, secret, lost, gone } = e {
        let stamp = judge_initiation(s.id, s.latest, m)->Ok_0;
        let (a, f) = (Fact::Accepted { stamp }, Fact::Made { nth: s.made, index, ours: false });
        let mid = State { past: s.past.push(a), latest: stamp, ..s };
        let x = t.sessions[index];
        assert(t.past =~= mid.past.push(f));
        assert(fits(s.past, a)) by {
            assert forall|k: int| 0 <= k < s.past.len() implies ((#[trigger] s.past[k]) matches Fact::Accepted { stamp: u } ==> u < stamp) by {
                assert(remembered(s, s.past[k]));
            }
        }
        good_push(s.past, a);
        assert(inv(mid)) by {
            assert forall|k: int| 0 <= k < mid.past.len() implies remembered(mid, #[trigger] mid.past[k]) by {
                if k < s.past.len() { assert(remembered(s, s.past[k])); }
            }
            assert forall|i: u32| #[trigger] mid.sessions.contains_key(i) implies session_ok(mid, mid.sessions[i]) by {
                assert(session_ok(s, s.sessions[i]));
                told_push(s.past, a, s.sessions[i]);
            }
        }
        created(mid, t, f, index);
    }
}

proof fn created(s: State, t: State, f: Fact, index: u32)
    requires
        inv(s), t.past == s.past.push(f), t.made == s.made + 1, t.clock == s.clock, t.latest == s.latest, t.seen == s.seen, t.wall == s.wall, t.steady == s.steady,
        t.sessions.contains_key(index), f == (Fact::Made { nth: s.made, index, ours: t.sessions[index].confirmed }),
        ({ let x = t.sessions[index]; x.nth == s.made && x.since == s.clock && x.sent <= 1 && x.next == 0 && x.got == Set::<nat>::empty() }),
        forall|i: u32| #[trigger] t.sessions.contains_key(i) && i != index ==> s.sessions.contains_key(i) && t.sessions[i] == s.sessions[i],
    ensures
        good(t.past),
        forall|i: u32| #[trigger] t.sessions.contains_key(i) ==> session_ok(t, t.sessions[i]),
        forall|i: u32, j: u32| t.sessions.contains_key(i) && t.sessions.contains_key(j) && i != j ==> #[trigger] t.sessions[i].nth != #[trigger] t.sessions[j].nth,
        forall|k: int| 0 <= k < t.past.len() ==> remembered(t, #[trigger] t.past[k]),
{
    assert(fits(s.past, f)) by {
        assert forall|k: int| 0 <= k < s.past.len() implies ((#[trigger] s.past[k]) matches Fact::Made { nth: n, index: _, ours: _ } ==> n < s.made) by {
            assert(remembered(s, s.past[k]));
        }
    }
    good_push(s.past, f);
    assert forall|k: int| 0 <= k < t.past.len() implies remembered(t, #[trigger] t.past[k]) by {
        if k < s.past.len() { assert(t.past[k] == s.past[k]); assert(remembered(s, s.past[k])); }
    }
    assert forall|i: u32| #[trigger] t.sessions.contains_key(i) implies session_ok(t, t.sessions[i]) by {
        if i == index { told_new(s, f, t.sessions[i]); } else {
            assert(session_ok(s, s.sessions[i]));
            told_push(s.past, f, s.sessions[i]);
        }
    }
    assert forall|i: u32, j: u32| t.sessions.contains_key(i) && t.sessions.contains_key(j) && i != j
        implies #[trigger] t.sessions[i].nth != #[trigger] t.sessions[j].nth by {
        if i != index { assert(session_ok(s, s.sessions[i])); }
        if j != index { assert(session_ok(s, s.sessions[j])); }
    }
}

/// A fact about a session that is there, which becomes `y` with it.
proof fn used(s: State, t: State, f: Fact, index: u32)
    requires
        inv(s), t.past == s.past.push(f), fits(s.past, f), t.made == s.made, t.clock == s.clock, t.latest == s.latest, t.seen == s.seen, t.wall == s.wall,
        t.steady == s.steady, s.sessions.contains_key(index), t.sessions == s.sessions.insert(index, t.sessions[index]),
        match f { Fact::Sent { nth, counter, age } | Fact::Took { nth, counter, age } => nth == s.sessions[index].nth, _ => false },
        t.sessions[index].nth == s.sessions[index].nth, session_ok(t, t.sessions[index]),
    ensures
        good(t.past),
        forall|i: u32| #[trigger] t.sessions.contains_key(i) ==> session_ok(t, t.sessions[i]),
        forall|i: u32, j: u32| t.sessions.contains_key(i) && t.sessions.contains_key(j) && i != j ==> #[trigger] t.sessions[i].nth != #[trigger] t.sessions[j].nth,
        forall|k: int| 0 <= k < t.past.len() ==> remembered(t, #[trigger] t.past[k]),
{
    good_push(s.past, f);
    assert(session_ok(s, s.sessions[index]));
    assert forall|k: int| 0 <= k < t.past.len() implies remembered(t, #[trigger] t.past[k]) by {
        if k < s.past.len() { assert(t.past[k] == s.past[k]); assert(remembered(s, s.past[k])); }
    }
    assert forall|i: u32| #[trigger] t.sessions.contains_key(i) implies session_ok(t, t.sessions[i]) by {
        if i != index {
            assert(session_ok(s, s.sessions[i]));
            assert(s.sessions[i].nth != s.sessions[index].nth);
            told_push(s.past, f, s.sessions[i]);
        }
    }
    assert forall|i: u32, j: u32| t.sessions.contains_key(i) && t.sessions.contains_key(j) && i != j
        implies #[trigger] t.sessions[i].nth != #[trigger] t.sessions[j].nth by {
        assert(t.sessions[i].nth == s.sessions[i].nth && t.sessions[j].nth == s.sessions[j].nth);
    }
}

proof fn step_complete(s: State, e: Event)
    requires inv(s), can(s, e), e is Complete,
    ensures inv(advance(s, e)),
{
    let t = advance(s, e);
    if let Event::Complete { m, gone } = e {
        let index = m.receiver;
        let f = Fact::Made { nth: s.made, index, ours: true };
        let g = Fact::Sent { nth: s.made, counter: 0, age: 0 };
        let mid = State { past: s.past.push(f), ..t };
        assert(t.past =~= mid.past.push(g));
        created(s, mid, f, index);
        assert(inv(mid));
        shown_push(s.past, f, s.made);
        assert(fits(mid.past, g)) by {
            assert forall|k: int| 0 <= k < mid.past.len() implies ((#[trigger] mid.past[k]) matches Fact::Sent { nth: n, counter: c, age: _ } ==> n == s.made ==> c < 0) by {
                if k < s.past.len() { assert(remembered(s, s.past[k])); }
            }
        }
        assert(session_ok(mid, mid.sessions[index]));
        told_push(mid.past, g, mid.sessions[index]);
        assert(t.sessions =~= mid.sessions.insert(index, t.sessions[index]));
        used(mid, t, g, index);
    }
}

proof fn step_deliver(s: State, e: Event)
    requires inv(s), can(s, e), e is Deliver,
    ensures inv(advance(s, e)),
{
    let t = advance(s, e);
    if let Event::Deliver { m } = e {
        let (x, y, c) = (s.sessions[m.receiver], t.sessions[m.receiver], m.counter as nat);
        let f = Fact::Took { nth: x.nth, counter: c, age: (s.clock - x.since) as nat };
        assert(session_ok(s, x));
        assert(fits(s.past, f));
        assert(told(t.past, y)) by {
            shown_push(s.past, f, x.nth);
            assert forall|k: int| 0 <= k < t.past.len() implies match #[trigger] t.past[k] {
                Fact::Sent { nth, counter, age } => nth == y.nth ==> counter < y.sent,
                Fact::Took { nth, counter, age } => nth == y.nth ==> y.got.contains(counter),
                _ => true,
            } by { if k < s.past.len() { assert(t.past[k] == s.past[k]); } }
        }
        assert(session_ok(t, y));
        used(s, t, f, m.receiver);
        assert forall|i: u32| !(#[trigger] t.sessions.contains_key(i) && t.pending.contains_key(i)) by { assert(t.sessions.contains_key(i) == s.sessions.contains_key(i)); }
    }
}

proof fn step_send(s: State, e: Event)
    requires inv(s), can(s, e), e is Send,
    ensures inv(advance(s, e)),
{
    let t = advance(s, e);
    if let Event::Send { from } = e {
        let i = s.current->0;
        let (x, y) = (s.sessions[i], t.sessions[i]);
        let f = Fact::Sent { nth: x.nth, counter: x.sent, age: (s.clock - x.since) as nat };
        assert(session_ok(s, x));
        assert(fits(s.past, f));
        assert(told(t.past, y)) by {
            shown_push(s.past, f, x.nth);
            assert forall|k: int| 0 <= k < t.past.len() implies match #[trigger] t.past[k] {
                Fact::Sent { nth, counter, age } => nth == y.nth ==> counter < y.sent,
                Fact::Took { nth, counter, age } => nth == y.nth ==> y.got.contains(counter),
                _ => true,
            } by { if k < s.past.len() { assert(t.past[k] == s.past[k]); } }
        }
        assert(session_ok(t, y));
        used(s, t, f, i);
        assert forall|j: u32| !(#[trigger] t.sessions.contains_key(j) && t.pending.contains_key(j)) by { assert(t.sessions.contains_key(j) == s.sessions.contains_key(j)); }
    }
}

pub proof fn step(s: State, e: Event)
    requires inv(s), can(s, e),
    ensures inv(advance(s, e)),
{
    match e {
        Event::Initiate { .. } => step_initiate(s, e),
        Event::Respond { .. } => step_respond(s, e),
        Event::Complete { .. } => step_complete(s, e),
        Event::Deliver { .. } => step_deliver(s, e),
        Event::Send { .. } => step_send(s, e),
        _ => step_quiet(s, e),
    }
}

pub proof fn theorem_wireguard_safe(t: Seq<State>)
    requires is_behavior::<T>(t, ()),
    ensures forall|i: int| 0 <= i < t.len() ==> inv(#[trigger] t[i]) && holds(t[i]),
    decreases t.len(),
{
    hide(inv);
    hide(holds);
    hide(can);
    hide(advance);
    if t.len() == 1 {
        initial_inv();
        inv_holds(t[0]);
    } else {
        let p = t.drop_last();
        assert(is_behavior::<T>(p, ())) by {
            assert(p[0] == t[0]);
            assert forall|i: int| 0 <= i < p.len() - 1 implies <T as crate::protocol::ghost_log_core::LogProtocol>::next(#[trigger] p[i], p[i + 1], ()) by {
                assert(t[i] == p[i] && t[i + 1] == p[i + 1]);
            }
        }
        theorem_wireguard_safe(p);
        let n = t.len() - 2;
        let e = choose|e: Event| can(t[n], e) && t[n + 1] == #[trigger] advance(t[n], e);
        assert(p[n] == t[n]);
        step(t[n], e);
        assert forall|i: int| 0 <= i < t.len() implies inv(#[trigger] t[i]) && holds(t[i]) by {
            if i < p.len() { assert(p[i] == t[i]); }
            inv_holds(t[i]);
        }
    }
}

// ---- the clauses, pair by pair ----

/// "discards packets containing timestamps less than or equal to it": the timestamps of the initiations accepted strictly increase.
pub proof fn stamps_increase(past: Seq<Fact>, i: int, j: int)
    requires good(past), 0 <= i < j < past.len(), past[i] is Accepted, past[j] is Accepted,
    ensures past[i]->stamp < past[j]->stamp,
{
    assert(past.take(j)[i] == past[i]);
}

/// A receive counter is accepted at most once.
pub proof fn counters_once(past: Seq<Fact>, i: int, j: int)
    requires good(past), 0 <= i < j < past.len(), past[i] is Took, past[j] is Took, past[i]->Took_nth == past[j]->Took_nth,
    ensures past[i]->Took_counter != past[j]->Took_counter,
{
    assert(past.take(j)[i] == past[i]);
}

/// The transmitted counter strictly increases within one session number. This makes no claim about keys across sessions.
pub proof fn counters_increase(past: Seq<Fact>, i: int, j: int)
    requires good(past), 0 <= i < j < past.len(), past[i] is Sent, past[j] is Sent, past[i]->Sent_nth == past[j]->Sent_nth,
    ensures past[i]->Sent_counter < past[j]->Sent_counter,
{
    assert(past.take(j)[i] == past[i]);
}

/// The timestamps sent increase with the host's clock, and never go back.
pub proof fn offers_increase(past: Seq<Fact>, i: int, j: int)
    requires good(past), 0 <= i < j < past.len(), past[i] is Offered, past[j] is Offered, stampable(past[j]->at),
    ensures number(tai64n(past[i]->at)) <= number(tai64n(past[j]->at)), past[i]->at < past[j]->at ==> number(tai64n(past[i]->at)) < number(tai64n(past[j]->at)),
{
    assert(past.take(j)[i] == past[i]);
    if past[i]->at < past[j]->at { later_is_greater(past[i]->at, past[j]->at); }
}

} // verus!
