//! The ghost journal of one tunnel: what came in from the host and the caller, and what went out, one entry for each action of the model.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_handle::{apply_all, GHist, GLog};
use crate::protocol::ghost_log_io::{recvd_gains, sent_gains, IoRec};
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::WireGuard::safety::{inv, step};
use crate::protocol::WireGuard::state::{T as P, *};
use super::index_table::{drew, Page};

verus! {

pub type Log = Seq<Entry<P>>;

/// What the log says came in, one item for each action.
pub open spec fn rx(l: Log) -> Seq<Seq<Input>>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = rx(l.drop_last());
        match l.last() { Entry::Recv(_, Msg::In(b)) => h.push(b), _ => h }
    }
}

/// What the log says went out.
pub open spec fn tx(l: Log) -> Seq<Msg>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = tx(l.drop_last());
        match l.last() { Entry::Send(_, m) => h.push(m), _ => h }
    }
}

/// The actions the log records.
pub open spec fn events(l: Log) -> Seq<Event>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let h = events(l.drop_last());
        match l.last() { Entry::Close(e) => h.push(e), _ => h }
    }
}

/// Several actions, one after the other: where they lead, that each was possible, and what went out.
pub open spec fn run(s: State, es: Seq<Event>) -> State
    decreases es.len(),
{
    if es.len() == 0 { s } else { advance(run(s, es.drop_last()), es.last()) }
}

pub open spec fn legal(s: State, es: Seq<Event>) -> bool
    decreases es.len(),
{
    es.len() == 0 || legal(s, es.drop_last()) && can(run(s, es.drop_last()), es.last())
}

pub open spec fn outs(s: State, es: Seq<Event>) -> Seq<Msg>
    decreases es.len(),
{
    if es.len() == 0 { seq![] } else { outs(s, es.drop_last()) + outputs(run(s, es.drop_last()), es.last()) }
}

pub open spec fn ins(es: Seq<Event>) -> Seq<Seq<Input>> { es.map_values(|e: Event| inputs(e)) }

/// The index that an action gives to an attempt or a session.
pub open spec fn index_of(e: Event) -> Seq<u32> {
    match e {
        Event::Initiate { index, secret, reading, lost } => seq![index],
        Event::Respond { m, index, secret, lost, gone } => seq![index],
        _ => seq![],
    }
}

/// The indices of several actions, in order.
pub open spec fn indexes(es: Seq<Event>) -> Seq<u32>
    decreases es.len(),
{
    if es.len() == 0 { seq![] } else { indexes(es.drop_last()) + index_of(es.last()) }
}

/// From nothing, these actions lead to `s`.
#[verifier::opaque]
pub open spec fn led_to(es: Seq<Event>, s: State) -> bool { s == run(initial(), es) }

pub struct Journal {
    pub log: Tracked<GLog<P>>,
    pub received: Tracked<GHist<Seq<Input>>>,
    pub sent: Tracked<GHist<Msg>>,
    pub input: Tracked<IoRec<Seq<Input>>>,
    pub output: Tracked<IoRec<Msg>>,
    /// This tunnel's page of the table's book: the numbers of the generator that it took are the indices of these actions.
    pub page: Tracked<Page>,
}

impl Journal {
    pub open spec fn state(&self) -> State { replay::<P>(self.log@@) }
    pub open spec fn events(&self) -> Seq<Event> { events(self.log@@) }

    pub open spec fn io_ok(&self) -> bool {
        &&& self.received@@ == rx(self.log@@)
        &&& self.input@@ == self.received@@
        &&& self.sent@@ == tx(self.log@@)
        &&& self.output@@ == self.sent@@
    }

    /// The numbers taken from the table are the indices that the actions gave, in order: none was taken for nothing.
    pub open spec fn numbered(&self) -> bool {
        let v = indexes(self.events());
        self.page@.value().len() == v.len() && forall|i: int| 0 <= i < v.len() ==> (#[trigger] self.page@.value()[i]).1 == v[i]
    }

    /// One number more was taken, for the index that `e` gives.
    pub open spec fn owes(&self, e: Event) -> bool {
        let (v, w) = (indexes(self.events()), self.page@.value());
        w.len() == v.len() + 1 && index_of(e) == seq![w.last().1] && forall|i: int| 0 <= i < v.len() ==> (#[trigger] w[i]).1 == v[i]
    }

    pub open spec fn inv(&self) -> bool { self.kept() && self.numbered() }

    pub open spec fn kept(&self) -> bool {
        &&& self.log@.start() == initial()
        &&& log_inv::<P>(self.log@@, ())
        &&& valid::<P>(self.log@@)
        &&& wf::<P>(self.log@@)
        &&& self.io_ok()
        &&& fully_closed::<P>(self.log@@)
        &&& self.log@.perm() is None
        &&& inv(self.state())
        &&& led_to(self.events(), self.state())
    }

    /// The actions recorded since `old`.
    pub open spec fn since(&self, old: Journal) -> Seq<Event> { self.events().skip(old.events().len() as int) }

    /// Exactly the actions `es` were recorded, with what came in for them and what went out.
    pub open spec fn did(&self, old: Journal, es: Seq<Event>) -> bool { self.inv() && self.grew(old, es) }

    pub open spec fn grew(&self, old: Journal, es: Seq<Event>) -> bool {
        &&& self.page@.id() == old.page@.id() && self.page@.key() == old.page@.key()
        &&& self.events() == old.events() + es && self.since(old) == es
        &&& self.state() == run(old.state(), es) && legal(old.state(), es)
        &&& recvd_gains(old.received@@, self.received@@, ins(es))
        &&& sent_gains(old.sent@@, self.sent@@, outs(old.state(), es))
        &&& log_grows::<P>(old.log@@, self.log@@)
    }

    pub(super) fn new(Tracked(page): Tracked<Page>) -> (j: Self)
        requires page.value().len() == 0,
        ensures j.page@ == page, j.inv(), j.state() == initial(), j.events() == Seq::<Event>::empty(), j.received@@ == Seq::<Seq<Input>>::empty(), j.sent@@ == Seq::<Msg>::empty(), j.log@@.len() == 0,
    {
        let tracked log = GLog::<P>::new(());
        proof {
            GLog::<P>::lemma_spec_of(seq![], ());
            log.lemma_ok();
            reveal(led_to);
        }
        let tracked received = GHist::<Seq<Input>>::new(seq![]);
        let tracked sent = GHist::<Msg>::new(seq![]);
        let tracked input = IoRec::<Seq<Input>>::new();
        let tracked output = IoRec::<Msg>::new();
        Journal { log: Tracked(log), received: Tracked(received), sent: Tracked(sent), input: Tracked(input), output: Tracked(output), page: Tracked(page) }
    }

    /// One action that gives no index.
    pub(super) fn act(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).inv(), can(old(self).state(), e), index_of(e).len() == 0,
        ensures
            self.inv(), self.did(*old(self), seq![e]), self.state() == advance(old(self).state(), e), self.page == old(self).page,
            self.events() == old(self).events().push(e), self.sent@@ == old(self).sent@@ + outputs(old(self).state(), e),
    {
        hide(Journal::kept);
        self.pass(Ghost(e));
        proof {
            indexes_push(old(self).events(), e);
            assert(indexes(self.events()) =~= indexes(old(self).events()));
        }
    }

    /// One action that gives an index: the number taken last.
    pub(super) fn act_with(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).kept(), can(old(self).state(), e), old(self).owes(e),
        ensures
            self.inv(), self.did(*old(self), seq![e]), self.state() == advance(old(self).state(), e), self.page == old(self).page,
            self.events() == old(self).events().push(e), self.sent@@ == old(self).sent@@ + outputs(old(self).state(), e),
    {
        hide(Journal::kept);
        self.pass(Ghost(e));
        proof {
            indexes_push(old(self).events(), e);
            assert(indexes(self.events()) =~= indexes(old(self).events()).push(self.page@.value().last().1));
        }
    }

    /// One action: what it takes from outside and what it hands out cross here.
    fn pass(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).kept(), can(old(self).state(), e),
        ensures
            self.kept(), self.grew(*old(self), seq![e]), self.state() == advance(old(self).state(), e), self.events() == old(self).events().push(e),
            self.page == old(self).page, self.sent@@ == old(self).sent@@ + outputs(old(self).state(), e),
    {
        proof {
            let s = self.state();
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            self.input.borrow_mut().cross(seq![inputs(e)]);
            self.output.borrow_mut().cross(outputs(s, e));
            step(s, e);
            let es = seq![e];
            assert(es.drop_last() =~= seq![]);
            reveal_with_fuel(run, 2);
            reveal_with_fuel(legal, 2);
            reveal_with_fuel(outs, 2);
            assert(outs(s, es) =~= outputs(s, e));
            assert(ins(es) =~= seq![inputs(e)]);
            assert(self.events() =~= old(self).events().push(e));
            assert(self.events().drop_last() =~= old(self).events());
            reveal(led_to);
            assert(self.events() =~= old(self).events() + es);
            assert(self.since(*old(self)) =~= es);
        }
    }
}

/// A number was drawn, for the index that `e` gives.
pub proof fn one_drawn(a: Journal, b: Journal, e: Event, v: u32)
    requires a.inv(), b == (Journal { page: b.page, ..a }), drew(a.page@, b.page@, v), index_of(e) == seq![v],
    ensures b.kept(), b.owes(e),
{
    hide(inv);
    let (p, q) = (a.page@.value(), b.page@.value());
    assert forall|i: int| 0 <= i < p.len() implies #[trigger] q[i] == p[i] by { assert(q.drop_last()[i] == q[i]); }
}

pub proof fn indexes_push(es: Seq<Event>, e: Event)
    ensures indexes(es.push(e)) == indexes(es) + index_of(e),
{
    assert(es.push(e).drop_last() =~= es);
}

pub proof fn run_more(s: State, a: Seq<Event>, b: Seq<Event>)
    ensures run(s, a + b) == run(run(s, a), b), legal(s, a + b) == (legal(s, a) && legal(run(s, a), b)), outs(s, a + b) == outs(s, a) + outs(run(s, a), b),
    decreases b.len(),
{
    hide(advance);
    hide(can);
    hide(outputs);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(outs(s, a) + outs(run(s, a), b) =~= outs(s, a));
    } else {
        run_more(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let (c, t) = (b.drop_last(), run(s, a));
        assert(run(s, a + b) == advance(run(s, a + c), b.last()));
        assert(run(t, b) == advance(run(t, c), b.last()));
        assert(outs(s, a + b) == outs(s, a + c) + outputs(run(s, a + c), b.last()));
        assert(outs(t, b) == outs(t, c) + outputs(run(t, c), b.last()));
        assert(outs(s, a + b) =~= outs(s, a) + outs(run(s, a), b));
    }
}

/// `a`, then `b`.
pub proof fn did_more(j0: Journal, j1: Journal, j2: Journal, a: Seq<Event>, b: Seq<Event>)
    requires j1.did(j0, a), j2.did(j1, b),
    ensures j2.did(j0, a + b), j2.since(j0) == a + b, j1.state() == run(j0.state(), a),
{
    hide(advance);
    hide(can);
    hide(outputs);
    hide(inputs);
    hide(inv);
    hide(Journal::inv);
    hide(run);
    hide(legal);
    hide(outs);
    run_more(j0.state(), a, b);
    assert(j2.events() =~= j0.events() + (a + b));
    assert(j2.since(j0) =~= a + b);
    assert(ins(a + b) =~= ins(a) + ins(b));
    assert(j2.received@@ =~= j0.received@@ + ins(a + b));
    assert(j2.sent@@ =~= j0.sent@@ + outs(j0.state(), a + b));
    lemma_log_grows_trans::<P>(j0.log@@, j1.log@@, j2.log@@);
}

/// Nothing was recorded.
pub proof fn did_nothing(j: Journal)
    requires j.inv(),
    ensures j.did(j, seq![]),
{
    hide(inv);
    assert(j.events() + Seq::<Event>::empty() =~= j.events());
    assert(j.since(j) =~= seq![]);
    assert(ins(seq![]) =~= seq![]);
    assert(j.received@@ + Seq::<Seq<Input>>::empty() =~= j.received@@);
    assert(j.sent@@ + Seq::<Msg>::empty() =~= j.sent@@);
    assert(j.log@@.take(j.log@@.len() as int) =~= j.log@@);
}

proof fn projections(l: Log, x: Entry<P>)
    ensures
        rx(l.push(x)) == match x { Entry::Recv(_, Msg::In(b)) => rx(l).push(b), _ => rx(l) },
        tx(l.push(x)) == match x { Entry::Send(_, m) => tx(l).push(m), _ => tx(l) },
        events(l.push(x)) == match x { Entry::Close(e) => events(l).push(e), _ => events(l) },
{
    assert(l.push(x).drop_last() =~= l);
}

/// One action, whole: its permission first, then its write, its message if it has one, and the close.
#[verifier::spinoff_prover]
proof fn record(tracked g: &mut GLog<P>, tracked received: &mut GHist<Seq<Input>>, tracked sent: &mut GHist<Msg>, e: Event)
    requires
        old(g).start() == initial(), old(g).perm() is None, fully_closed::<P>(old(g)@), valid::<P>(old(g)@),
        old(received)@ == rx(old(g)@), old(sent)@ == tx(old(g)@), can(replay::<P>(old(g)@), e),
    ensures
        g.start() == initial(), g.perm() is None, fully_closed::<P>(g@), valid::<P>(g@), log_inv::<P>(g@, ()), wf::<P>(g@),
        replay::<P>(g@) == advance(replay::<P>(old(g)@), e),
        received@ == rx(g@), sent@ == tx(g@), events(g@) == events(old(g)@).push(e),
        received@ == old(received)@ + seq![inputs(e)],
        sent@ == old(sent)@ + outputs(replay::<P>(old(g)@), e),
        log_grows::<P>(old(g)@, g@),
{
    hide(can);
    hide(advance);
    hide(outputs);
    hide(inputs);
    g.lemma_ok();
    let l = g@;
    let s = replay::<P>(l);
    let t = advance(s, e);
    let x = Entry::<P>::Recv(0, Msg::In(inputs(e)));
    let out = outputs(s, e);
    one_output(s, e);
    let perm = Perm::<P> { label: e, post: t, sends: out };
    let w = seq![((), t)];
    assert(apply_all::<P>(s, w) == t) by {
        reveal_with_fuel(apply_all, 2);
        assert(w.drop_first() =~= seq![]);
    }
    lemma_seg_open::<P>(l, x, ());
    lemma_log_grows_push::<P>(l, x);
    lemma_valid_push::<P>(l, x);
    projections(l, x);
    g.open_with(x, perm, w);
    received.push(inputs(e));
    assert(received@ =~= old(received)@ + seq![inputs(e)]);

    let l1 = g@;
    let set = Entry::<P>::Set((), t);
    lemma_seg_set::<P>(l1, (), t, ());
    lemma_log_grows_push::<P>(l1, set);
    lemma_log_grows_trans::<P>(l, l1, l1.push(set));
    lemma_valid_push::<P>(l1, set);
    projections(l1, set);
    g.set_next((), t);
    assert(w.drop_first() =~= seq![]);

    if out.len() > 0 {
        let l2 = g@;
        let m = out[0];
        let msg = Entry::<P>::Send(1, m);
        lemma_seg_send::<P>(l2, 1, m, ());
        lemma_log_grows_push::<P>(l2, msg);
        lemma_log_grows_trans::<P>(l, l2, l2.push(msg));
        lemma_valid_push::<P>(l2, msg);
        projections(l2, msg);
        assert(perm.sends.take(0) =~= seq![]);
        g.send(1, m);
        sent.push(m);
    }
    assert(sent@ =~= old(sent)@ + out);

    let l3 = g@;
    let close = Entry::<P>::Close(e);
    assert(seg_sends::<P>(l3) =~= perm.sends);
    lemma_log_grows_push::<P>(l3, close);
    lemma_log_grows_trans::<P>(l, l3, l3.push(close));
    lemma_valid_push::<P>(l3, close);
    projections(l3, close);
    lemma_replay_push_passive::<P>(l3, close);
    g.lemma_owed();
    g.close_done();
    g.lemma_ok();
}

/// An action hands out one message or none.
proof fn one_output(s: State, e: Event)
    ensures outputs(s, e).len() <= 1, outputs(s, e).len() == 1 ==> !(outputs(s, e)[0] is In),
{
}

} // verus!
