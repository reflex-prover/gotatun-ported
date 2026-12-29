//! What a tunnel notes beside the state of the model, for the caller's statistics and for the timers: how many octets went out and came in, and times.
//! Each is tied to the log, so that a tunnel has no room in these fields for anything else.
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_fundamental_div_mod_converse, lemma_small_mod};
use vstd::prelude::*;
use crate::protocol::WireGuard::messages::*;
use crate::protocol::WireGuard::state::{advance, initial, Event, Msg, State};
use super::journal::run;
use super::time::Duration;
use super::timers::Timers;

verus! {

// ---- octets ----

/// A counter of octets begins at 0 again after its greatest value.
pub open spec fn turnover() -> int { usize::MAX + 1 }

/// The length of a message on the wire: sections 5.4.2 to 5.4.7. A data message has a header of 16 octets.
pub open spec fn wire_len(w: Wire) -> nat {
    match w { Wire::Initiation(_) => 148, Wire::Response(_) => 92, Wire::CookieReply(_) => 64, Wire::Data(m) => m.packet.len() + 16 }
}

/// The octets of all messages that went out.
pub open spec fn octets_out(v: Seq<Msg>) -> nat
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { octets_out(v.drop_last()) + match v.last() { Msg::Net(w) => wire_len(w), _ => 0 } }
}

/// The octets of all packets that the caller got.
pub open spec fn octets_got(v: Seq<Msg>) -> nat
    decreases v.len(),
{
    if v.len() == 0 { 0 } else { octets_got(v.drop_last()) + match v.last() { Msg::Tun(p) => p.len(), _ => 0 } }
}

/// The octets of the handshake messages that were taken. (source: code; a cookie is not counted, nor is anything that was refused)
pub open spec fn octets_shaken(es: Seq<Event>) -> nat
    decreases es.len(),
{
    if es.len() == 0 { 0 } else { octets_shaken(es.drop_last()) + shaken(es.last()) }
}

pub open spec fn shaken(e: Event) -> nat { if e is Respond { 148 } else if e is Complete { 92 } else { 0 } }

/// Both counters say what the log says.
#[verifier::opaque]
pub open spec fn counted(tx: usize, rx: usize, es: Seq<Event>, sent: Seq<Msg>) -> bool {
    wraps(tx, octets_out(sent)) && wraps(rx, octets_shaken(es) + octets_got(sent))
}

pub proof fn nothing_counted(es: Seq<Event>, sent: Seq<Msg>)
    requires es.len() == 1, es[0] is Open, sent.len() == 0,
    ensures counted(0, 0, es, sent),
{
    reveal(counted);
    reveal_with_fuel(octets_shaken, 2);
    assert(es.drop_last() =~= seq![]);
    wraps_small(0);
}

/// `a` is `n`, but for the turns.
pub open spec fn wraps(a: usize, n: nat) -> bool { a == n as int % turnover() }

pub proof fn wraps_small(a: usize)
    ensures wraps(a, a as nat),
{
    lemma_small_mod(a as nat, turnover() as nat);
}

/// The counter goes on by `b`, which is `n` octets.
pub proof fn goes_on(a: usize, b: usize, m: nat, n: nat)
    requires a == m || wraps(a, m), b == n || wraps(b, n),
    ensures wraps(a.wrapping_add(b), m + n),
{
    let t = turnover();
    wraps_small(a);
    wraps_small(b);
    lemma_add_mod_noop(m as int, n as int, t);
    if a + b < t { lemma_small_mod((a + b) as nat, t as nat); } else { lemma_fundamental_div_mod_converse(a + b, t, 1, a + b - t); }
}

/// What one action adds to each counter, if it hands out no more than one message.
pub open spec fn adds_out(out: Seq<Msg>) -> nat { if out.len() == 0 { 0 } else { match out[0] { Msg::Net(w) => wire_len(w), _ => 0 } } }
pub open spec fn adds_in(e: Event, out: Seq<Msg>) -> nat { shaken(e) + if out.len() == 0 { 0 } else { match out[0] { Msg::Tun(p) => p.len(), _ => 0 } } }

/// One action more, with what it sends.
pub proof fn counted_more(tx: usize, rx: usize, es: Seq<Event>, sent: Seq<Msg>, e: Event, out: Seq<Msg>, t: usize, r: usize)
    requires
        counted(tx, rx, es, sent), out.len() <= 1, t == adds_out(out) || wraps(t, adds_out(out)), r == adds_in(e, out) || wraps(r, adds_in(e, out)),
    ensures counted(tx.wrapping_add(t), rx.wrapping_add(r), es.push(e), sent + out),
{
    reveal(counted);
    reveal_with_fuel(octets_out, 2);
    reveal_with_fuel(octets_got, 2);
    assert(es.push(e).drop_last() =~= es);
    if out.len() == 0 { assert(sent + out =~= sent); } else {
        assert(out.drop_last() =~= seq![]);
        assert((sent + out).drop_last() =~= sent);
        assert((sent + out).last() == out[0]);
    }
    goes_on(tx, t, octets_out(sent), octets_out(out));
    goes_on(rx, r, octets_shaken(es) + octets_got(sent), shaken(e) + octets_got(out));
}

// ---- times ----

/// The times that the tunnel's clock has shown: 0 when it was made, and what it said after each action.
#[verifier::opaque]
pub open spec fn shown_times(es: Seq<Event>) -> Set<nat>
    decreases es.len(),
{
    if es.len() == 0 { Set::empty().insert(0) } else { shown_times(es.drop_last()).insert(run(initial(), es).clock) }
}

/// Every time that the timers keep is one of `v`.
#[verifier::opaque]
pub open spec fn times_of(t: Timers, v: Set<nat>) -> bool {
    &&& v.contains(0)
    &&& forall|i: int| 0 <= i < 9 ==> v.contains(#[trigger] t.timers@[i] as nat)
    &&& forall|i: int| 0 <= i < 8 ==> v.contains(#[trigger] t.session_timers@[i] as nat)
    &&& t.want_keepalive matches Some(x) ==> v.contains(x as nat)
    &&& t.want_handshake matches Some(x) ==> v.contains(x as nat)
}

/// `b` keeps no time that `a` does not keep, but for `now`.
pub open spec fn times_from(a: Timers, b: Timers, now: nat) -> bool { forall|v: Set<nat>| #[trigger] times_of(a, v) && v.contains(now) ==> times_of(b, v) }

pub proof fn nothing_kept(t: Timers, es: Seq<Event>)
    requires
        forall|i: int| 0 <= i < 9 ==> #[trigger] t.timers@[i] == 0, forall|i: int| 0 <= i < 8 ==> #[trigger] t.session_timers@[i] == 0, t.want_keepalive is None, t.want_handshake is None,
        es.len() == 1,
    ensures times_of(t, shown_times(es)),
{
    reveal(times_of);
    reveal_with_fuel(shown_times, 2);
}

pub proof fn session_time_set(a: Timers, b: Timers, i: int, x: Duration)
    requires b == (Timers { session_timers: b.session_timers, ..a }), 0 <= i < 8, b.session_timers@ == a.session_timers@.update(i, x),
    ensures times_from(a, b, x as nat),
{
    reveal(times_of);
}

/// To forget since when something is wanted brings no new time.
pub proof fn forgotten(a: Timers, b: Timers)
    requires
        b == (Timers { want_keepalive: b.want_keepalive, want_handshake: b.want_handshake, persistent_keepalive_due: b.persistent_keepalive_due, ..a }),
        b.want_keepalive is None || b.want_keepalive == a.want_keepalive, b.want_handshake is None || b.want_handshake == a.want_handshake,
    ensures no_new_time(a, b), a.wf() ==> b.wf(),
{
    reveal(times_of);
}

pub open spec fn no_new_time(a: Timers, b: Timers) -> bool { forall|v: Set<nat>| #[trigger] times_of(a, v) ==> times_of(b, v) }

/// The clock is set, or another time is set to 0 or to what the clock says.
pub proof fn time_set(a: Timers, b: Timers, i: int, x: Duration)
    requires b == (Timers { timers: b.timers, ..a }), 0 <= i < 9, b.timers@ == a.timers@.update(i, x),
    ensures times_from(a, b, x as nat), x == 0 || x == a.timers@[0] ==> no_new_time(a, b),
{
    reveal(times_of);
}

pub proof fn times_on(a: Timers, b: Timers, c: Timers, now: nat)
    requires times_from(a, b, now), times_from(b, c, now),
    ensures times_from(a, c, now),
{
}

pub proof fn no_new_on(a: Timers, b: Timers, c: Timers)
    requires no_new_time(a, b), no_new_time(b, c),
    ensures no_new_time(a, c),
{
}

pub proof fn times_stay(a: Timers, b: Timers, v: Set<nat>)
    requires times_of(a, v), no_new_time(a, b),
    ensures times_of(b, v),
{
}

/// One action more, after which the clock says `now`.
pub proof fn shown_more(a: Timers, b: Timers, es: Seq<Event>, e: Event, now: nat)
    requires times_of(a, shown_times(es)), times_from(a, b, now), run(initial(), es.push(e)).clock == now,
    ensures times_of(b, shown_times(es.push(e))),
{
    let v = shown_times(es);
    reveal_with_fuel(shown_times, 1);
    assert(es.push(e).drop_last() =~= es);
    assert(times_of(a, v.insert(now))) by { reveal(times_of); }
}

} // verus!
