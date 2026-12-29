//! The states and actions of one end of a tunnel. Times are in nanoseconds.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};
use crate::protocol::ghost_log_local::LocalInv;
use super::crypto::*;
use super::messages::*;

verus! {

/// Section 6.1: Reject-After-Messages, 2^64 - 2^13 - 1.
pub open spec fn message_limit() -> nat { 0xffff_ffff_ffff_dfff }
/// Section 6.1: Reject-After-Time, 180 seconds.
pub open spec fn session_age() -> nat { 180_000_000_000 }
/// Section 6.1: Rekey-Attempt-Time, 90 seconds.
pub open spec fn attempt_time() -> nat { 90_000_000_000 }
/// Section 5.4.4: a cookie is used for 120 seconds.
pub open spec fn cookie_age() -> nat { 120_000_000_000 }
/// Section 5.4.6: how far behind the greatest counter a packet may be. (source: code; the paper leaves the size open)
pub open spec fn window() -> nat { 8192 }
/// How many packets wait for a session. (source: code)
pub open spec fn room() -> nat { 256 }

/// A secure session: the keys of one completed key derivation, and what was sent and received under them.
pub struct Session {
    /// It is the `nth` session of this end. Indices are used again; this number is not.
    pub nth: nat,
    /// The peer's index for it.
    pub peer: u32,
    pub recv: Bytes,
    pub send: Bytes,
    /// "a counter for each direction": the packets sent, and so the next counter.
    pub sent: nat,
    /// The counters of the packets accepted, and one more than the greatest of them.
    pub got: Set<nat>,
    pub next: nat,
    /// The peer has shown that it has the keys: by the response, or by data that opens under them (section 6.3).
    pub confirmed: bool,
    /// When it was created.
    pub since: nat,
}

/// What happened, for the properties: `nth` names the session.
pub enum Fact {
    /// A session was created, by the peer's response (`ours`) or by ours, and got this receiver index.
    Made { nth: nat, index: u32, ours: bool },
    /// A data message was sent under it, at this age of the session.
    Sent { nth: nat, counter: nat, age: nat },
    /// A data message was accepted under it.
    Took { nth: nat, counter: nat, age: nat },
    /// An initiation was sent, stamped with this time after 1970.
    Offered { at: nat },
    /// An initiation was accepted, with this timestamp.
    Accepted { stamp: nat },
}

pub struct State {
    pub open: bool,
    pub id: Identity,
    /// The wall clock and the steady clock when the tunnel was made: a timestamp is the first, advanced by the second.
    pub wall: nat,
    pub steady: nat,
    /// `clock` counts from this reading of the steady clock, and is the last one at which the host ran the timers.
    pub zero: nat,
    pub clock: nat,
    /// The last reading of the steady clock: it never goes back.
    pub seen: nat,
    /// "the greatest timestamp received"
    pub latest: nat,
    /// Initiations that a response may still answer, by our index; `trying` is the one sent last, while it is one of them.
    pub pending: Map<u32, Pending>,
    pub trying: Option<u32>,
    /// When this attempt at a handshake began.
    pub began: nat,
    /// The sessions, by our index.
    pub sessions: Map<u32, Session>,
    pub current: Option<u32>,
    pub made: nat,
    /// When a session was last created.
    pub established: nat,
    /// The timers gave up on the peer, and nothing was begun since.
    pub gave_up: bool,
    /// Of the last handshake message sent: its index and mac1.
    pub asked: Option<(u32, Bytes)>,
    pub cookie: Option<Bytes>,
    pub cookie_at: nat,
    /// Packets waiting for a session.
    pub waiting: Seq<Bytes>,
    pub past: Seq<Fact>,
}

pub open spec fn initial() -> State {
    let none = Seq::<u8>::empty();
    State {
        open: false, id: Identity { secret: none, public: none, peer: none, psk: none }, wall: 0, steady: 0, zero: 0, clock: 0, seen: 0, latest: 0,
        pending: Map::empty(), trying: None, began: 0, sessions: Map::empty(), current: None, made: 0, established: 0, gave_up: false,
        asked: None, cookie: None, cookie_at: 0, waiting: Seq::empty(), past: Seq::empty(),
    }
}

/// Where a packet to send comes from.
pub enum From {
    /// The caller, who also says how long a packet may become by padding.
    Caller { packet: Bytes, mtu: nat },
    /// The caller, who does not want it padded. (source: code; for cover traffic)
    Raw { packet: Bytes },
    /// The first of the waiting packets.
    Queue { mtu: nat },
    /// The keepalive timers (section 6.5): an empty packet.
    Timer,
}

#[allow(inconsistent_fields)]
pub enum Event {
    /// The tunnel is made: who it is for, the wall clock and the steady clock for timestamps, and the steady clock for the timers.
    Open { id: Identity, wall: nat, steady: nat, zero: nat },
    /// The host runs the timers.
    Clock { reading: nat },
    /// All timers start again, which nothing depends on: there is no session and no attempt.
    Restart { reading: nat },
    /// A handshake is begun, or tried again. `lost` is an older attempt that can no longer be answered.
    Initiate { index: u32, secret: Bytes, reading: nat, lost: Option<u32> },
    /// An initiation is accepted and answered. `gone` is the session that makes room for the new one.
    Respond { m: Initiation, index: u32, secret: Bytes, lost: Option<u32>, gone: Option<u32> },
    /// A response is accepted, and confirmed with an empty packet.
    Complete { m: Response, gone: Option<u32> },
    Cookie { m: CookieReply },
    Deliver { m: Data },
    /// A message is not taken: nothing changes, and the caller learns why.
    Refuse { m: Wire },
    Send { from: From },
    /// There is no session to send under: the packet waits, if there is room.
    Wait { from: From },
    /// The caller drops all sessions, attempts and waiting packets.
    Reset { reading: nat },
    SetKey { secret: Bytes, public: Bytes },
    SetPsk { psk: Bytes },
}

/// What crosses the boundary with the action, both ways.
pub enum Msg {
    In(Seq<Input>),
    Net(Wire),
    /// To the caller: a packet of the peer, or why a message was not taken.
    Tun(Bytes),
    Refused(Why),
}

pub enum Input {
    Net(Wire),
    Tun { packet: Bytes, mtu: nat },
    Raw(Bytes),
    Mtu(nat),
    Wall(nat),
    Steady(nat),
    /// A fresh ephemeral private key, from the host's random source.
    Secret(Bytes),
    /// A fresh index, from the table that all tunnels of the host share.
    Index(u32),
    Id(Identity),
    Key { secret: Bytes, public: Bytes },
    Psk(Bytes),
    Reset,
}

pub open spec fn supply(from: From) -> Seq<Input> {
    match from {
        From::Caller { packet, mtu } => seq![Input::Tun { packet, mtu }],
        From::Raw { packet } => seq![Input::Raw(packet)],
        From::Queue { mtu } => seq![Input::Mtu(mtu)],
        From::Timer => seq![],
    }
}

pub open spec fn inputs(e: Event) -> Seq<Input> {
    match e {
        Event::Open { id, wall, steady, zero } => seq![Input::Id(id), Input::Wall(wall), Input::Steady(steady), Input::Steady(zero)],
        Event::Clock { reading } => seq![Input::Steady(reading)],
        Event::Restart { reading } => seq![Input::Steady(reading)],
        Event::Initiate { index, secret, reading, lost } => seq![Input::Index(index), Input::Secret(secret), Input::Steady(reading)],
        Event::Respond { m, index, secret, lost, gone } => seq![Input::Net(Wire::Initiation(m)), Input::Secret(secret), Input::Index(index)],
        Event::Complete { m, gone } => seq![Input::Net(Wire::Response(m))],
        Event::Cookie { m } => seq![Input::Net(Wire::CookieReply(m))],
        Event::Deliver { m } => seq![Input::Net(Wire::Data(m))],
        Event::Refuse { m } => seq![Input::Net(m)],
        Event::Send { from } => supply(from),
        Event::Wait { from } => supply(from),
        Event::Reset { reading } => seq![Input::Reset, Input::Steady(reading)],
        Event::SetKey { secret, public } => seq![Input::Key { secret, public }],
        Event::SetPsk { psk } => seq![Input::Psk(psk)],
    }
}

// ---- what is taken ----

/// Section 5.4.6: a message under a session is taken once, below the limit, if it is not too far behind and opens.
pub open spec fn judge_under(x: Session, m: Data) -> Result<Bytes, Why> {
    if m.counter >= message_limit() { Err(Why::Spent) }
    else if m.counter + window() < x.next { Err(Why::TooOld) }
    else if x.got.contains(m.counter as nat) { Err(Why::Repeated) }
    else {
        match open(x.recv, nonce(m.counter), m.packet, seq![]) { None => Err(Why::Forged), Some(p) => Ok(p) }
    }
}

pub open spec fn judge_data(s: State, m: Data) -> Result<Bytes, Why> {
    if !s.sessions.contains_key(m.receiver) { Err(Why::NoSession) } else { judge_under(s.sessions[m.receiver], m) }
}

/// `None`: the message is taken.
pub open spec fn objection(s: State, w: Wire) -> Option<Why> {
    match w {
        Wire::Initiation(m) => judge_initiation(s.id, s.latest, m).err(),
        Wire::Response(m) => if !s.pending.contains_key(m.receiver) { Some(Why::Unexpected) } else {
            judge_response(s.id, s.pending[m.receiver], m).err()
        },
        Wire::CookieReply(m) => judge_cookie(s.id, s.asked, m).err(),
        Wire::Data(m) => judge_data(s, m).err(),
    }
}

// ---- time ----

/// The time from `zero` to a reading of the steady clock, never less than `least`.
pub open spec fn elapsed(reading: nat, zero: nat, least: nat) -> nat {
    let d = if reading >= zero { (reading - zero) as nat } else { 0 };
    if d >= least { d } else { least }
}

/// The time after 1970 that a timestamp taken at this reading holds.
pub open spec fn date(s: State, reading: nat) -> nat { s.wall + elapsed(reading, s.steady, 0) }

pub open spec fn too_old(now: nat, x: Session) -> bool { now - x.since > session_age() }

/// Section 6.2: a session older than Reject-After-Time is no longer used, in either direction.
pub open spec fn drop_old(s: State, now: nat) -> State {
    let live = s.sessions.restrict(s.sessions.dom().filter(|i: u32| !too_old(now, s.sessions[i])));
    State {
        clock: now,
        sessions: live,
        current: match s.current { Some(i) => if live.contains_key(i) { Some(i) } else { None }, None => None },
        ..s
    }
}

/// Nothing is left of any session or attempt.
pub open spec fn cleared(s: State) -> State {
    State { pending: Map::empty(), trying: None, sessions: Map::empty(), current: None, waiting: Seq::empty(), ..s }
}

/// Section 6.3: "If no new secure session is created after (Reject-After-Time x 3) seconds, the current secure session, the previous secure
/// session, and potentially the next secure session are discarded and zeroed out, in addition to any possible partially-completed handshake
/// states and ephemeral keys." Section 6.4: "This reinitiation is attempted for Rekey-Attempt-Time seconds before giving up".
pub open spec fn hopeless(s: State) -> bool {
    s.clock - s.established >= 3 * session_age() || (s.trying is Some && s.clock - s.began >= attempt_time())
}

pub open spec fn run_timers(s: State, reading: nat) -> State {
    let t = drop_old(State { seen: reading, ..s }, elapsed(reading, s.zero, s.clock));
    if t.gave_up { t } else {
        let u = if t.cookie is Some && t.clock - t.cookie_at >= cookie_age() { State { cookie: None, ..t } } else { t };
        if hopeless(u) { State { gave_up: true, ..cleared(u) } } else { u }
    }
}

pub open spec fn restarted(s: State, reading: nat) -> State {
    let now = elapsed(reading, s.zero, s.clock);
    State { clock: now, seen: reading, established: now, began: now, cookie_at: now, ..s }
}

// ---- handshakes ----

/// An index that names nothing of ours.
pub open spec fn unused(s: State, index: u32) -> bool { !s.sessions.contains_key(index) && !s.pending.contains_key(index) }

pub open spec fn without<V>(m: Map<u32, V>, i: Option<u32>) -> Map<u32, V> { match i { Some(i) => m.remove(i), None => m } }

/// As many of the sessions made last stay, whatever comes: section 6.3 has three, "the current secure session, the previous secure session, and
/// potentially the next secure session".
pub open spec fn recent() -> nat { 3 }

/// The session that goes is one that is there, not the one in use, and none of the last three made; and of those made before it only
/// such stay as the peer has confirmed. (source: code, but for the number)
pub open spec fn may_go(s: State, gone: Option<u32>) -> bool {
    gone matches Some(i) ==> {
        &&& s.sessions.contains_key(i) && s.current != Some(i) && s.sessions[i].nth + recent() < s.made
        &&& forall|j: u32| #[trigger] s.sessions.contains_key(j) && s.sessions[j].nth < s.sessions[i].nth ==> s.sessions[j].confirmed
    }
}

pub open spec fn begun(s: State, index: u32, secret: Bytes, reading: nat) -> Initiation {
    initiation(s.id, index, secret, date(s, reading), s.cookie)
}

pub open spec fn new_session(s: State, peer: u32, keys: (Bytes, Bytes), ours: bool) -> Session {
    Session {
        nth: s.made, peer, recv: keys.0, send: keys.1, sent: if ours { 1 } else { 0 }, got: Set::empty(), next: 0, confirmed: ours,
        since: s.clock,
    }
}

// ---- transport data ----

/// A packet can be sent: there is a session in use, its keys are confirmed, and it has not reached the limit.
pub open spec fn can_send(s: State) -> bool {
    s.current matches Some(i) && s.sessions.contains_key(i) && s.sessions[i].confirmed && s.sessions[i].sent < message_limit()
}

pub open spec fn plain(s: State, from: From) -> Bytes {
    match from {
        From::Caller { packet, mtu } => pad(packet, mtu),
        From::Raw { packet } => packet,
        From::Queue { mtu } => pad(s.waiting[0], mtu),
        From::Timer => seq![],
    }
}

pub open spec fn rest(s: State, from: From) -> Seq<Bytes> { if from is Queue { s.waiting.skip(1) } else { s.waiting } }

/// "msg.receiver := I_m'; msg.counter := N^send; msg.packet := Aead(T^send, N^send, P, e)"
pub open spec fn data(x: Session, counter: nat, p: Bytes) -> Data {
    Data { receiver: x.peer, counter: counter as u64, packet: aead(x.send, counter as u64, p, seq![]) }
}

/// The session after accepting counter `c` under it.
pub open spec fn taken(x: Session, c: nat) -> Session {
    Session { got: x.got.insert(c), next: if c >= x.next { c + 1 } else { x.next }, confirmed: true, ..x }
}

/// Session choice on delivery compares timer readings. A tie favors the session receiving data.
pub open spec fn newest(s: State, i: u32) -> Option<u32> {
    match s.current { Some(c) => if s.sessions[i].since >= s.sessions[c].since { Some(i) } else { Some(c) }, None => Some(i) }
}

// ---- the actions ----

/// The last reading of the steady clock that an action takes.
pub open spec fn reading_of(e: Event) -> Option<nat> {
    match e {
        Event::Open { id, wall, steady, zero } => Some(zero),
        Event::Clock { reading } | Event::Restart { reading } | Event::Reset { reading } => Some(reading),
        Event::Initiate { index, secret, reading, lost } => Some(reading),
        _ => None,
    }
}

pub open spec fn can(s: State, e: Event) -> bool {
    &&& s.open == !(e is Open)
    &&& reading_of(e) matches Some(r) ==> r >= s.seen
    &&& match e {
        Event::Open { id, wall, steady, zero } => zero >= steady && id.public == public_of(id.secret),
        Event::Clock { reading } => true,
        Event::Restart { reading } => s.sessions == Map::<u32, Session>::empty() && s.pending == Map::<u32, Pending>::empty(),
        Event::Initiate { index, secret, reading, lost } => unused(s, index)
            // after giving up, a new attempt has times of its own
            && (s.gave_up ==> s.established == s.clock)
            && (lost matches Some(i) ==> s.pending.contains_key(i) && s.trying != Some(i)),
        Event::Respond { m, index, secret, lost, gone } => objection(s, Wire::Initiation(m)) is None
            && (lost matches Some(i) ==> s.pending.contains_key(i) && s.trying != Some(i))
            && !s.sessions.contains_key(index) && !without(s.pending, lost).contains_key(index) && may_go(s, gone),
        Event::Complete { m, gone } => objection(s, Wire::Response(m)) is None && may_go(s, gone),
        Event::Cookie { m } => objection(s, Wire::CookieReply(m)) is None,
        Event::Deliver { m } => objection(s, Wire::Data(m)) is None,
        Event::Refuse { m } => objection(s, m) is Some,
        Event::Send { from } => can_send(s) && (from is Queue ==> s.waiting.len() > 0),
        Event::Wait { from } => !can_send(s) && (from is Queue ==> s.waiting.len() > 0) && !(from is Raw),
        Event::Reset { reading } => true,
        Event::SetKey { secret, public } => public == public_of(secret),
        Event::SetPsk { psk } => true,
    }
}

pub open spec fn advance(s: State, e: Event) -> State {
    match e {
        Event::Open { id, wall, steady, zero } => State { open: true, id, wall, steady, zero, seen: zero, ..s },
        Event::Clock { reading } => run_timers(s, reading),
        Event::Restart { reading } => restarted(s, reading),
        Event::Initiate { index, secret, reading, lost } => {
            let m = begun(s, index, secret, reading);
            State {
                pending: without(s.pending, lost).insert(index, Pending { secret, at: initiated(s.id, secret, m) }),
                trying: Some(index),
                began: if s.trying is None { s.clock } else { s.began },
                gave_up: false,
                seen: reading,
                asked: Some((index, m.mac1)),
                past: s.past.push(Fact::Offered { at: date(s, reading) }),
                ..s
            }
        },
        Event::Respond { m, index, secret, lost, gone } => {
            let x = new_session(s, m.sender, responder_keys(s.id, m, secret), false);
            let stamp = judge_initiation(s.id, s.latest, m)->Ok_0;
            State {
                latest: stamp,
                pending: without(s.pending, lost),
                trying: None,
                sessions: without(s.sessions, gone).insert(index, x),
                made: s.made + 1,
                established: s.clock,
                gave_up: false,
                asked: Some((index, response(s.id, m, index, secret, s.cookie).mac1)),
                past: s.past + seq![Fact::Accepted { stamp }, Fact::Made { nth: s.made, index, ours: false }],
                ..s
            }
        },
        Event::Complete { m, gone } => {
            let x = new_session(s, m.sender, initiator_keys(s.id, s.pending[m.receiver], m), true);
            State {
                pending: s.pending.remove(m.receiver),
                trying: if s.trying == Some(m.receiver) { None } else { s.trying },
                sessions: without(s.sessions, gone).insert(m.receiver, x),
                current: Some(m.receiver),
                made: s.made + 1,
                established: s.clock,
                past: s.past + seq![Fact::Made { nth: s.made, index: m.receiver, ours: true }, Fact::Sent { nth: s.made, counter: 0, age: 0 }],
                ..s
            }
        },
        Event::Cookie { m } => State { cookie: Some(judge_cookie(s.id, s.asked, m)->Ok_0), cookie_at: s.clock, ..s },
        Event::Deliver { m } => {
            let x = s.sessions[m.receiver];
            let c = m.counter as nat;
            State {
                sessions: s.sessions.insert(m.receiver, taken(x, c)),
                current: newest(s, m.receiver),
                past: s.past.push(Fact::Took { nth: x.nth, counter: c, age: (s.clock - x.since) as nat }),
                ..s
            }
        },
        Event::Refuse { m } => s,
        Event::Send { from } => {
            let i = s.current->0;
            let x = s.sessions[i];
            State {
                sessions: s.sessions.insert(i, Session { sent: x.sent + 1, ..x }),
                waiting: rest(s, from),
                past: s.past.push(Fact::Sent { nth: x.nth, counter: x.sent, age: (s.clock - x.since) as nat }),
                ..s
            }
        },
        Event::Wait { from } => {
            let q = rest(s, from);
            State { waiting: if q.len() < room() { q.push(plain(s, from)) } else { q }, ..s }
        },
        Event::Reset { reading } => restarted(State { gave_up: false, ..cleared(s) }, reading),
        Event::SetKey { secret, public } => State {
            id: Identity { secret, public, ..s.id }, pending: Map::empty(), trying: None, sessions: Map::empty(), current: None, gave_up: false, ..s
        },
        Event::SetPsk { psk } => State { id: Identity { psk, ..s.id }, ..s },
    }
}

pub open spec fn outputs(s: State, e: Event) -> Seq<Msg> {
    match e {
        Event::Initiate { index, secret, reading, lost } => seq![Msg::Net(Wire::Initiation(begun(s, index, secret, reading)))],
        Event::Respond { m, index, secret, lost, gone } => seq![Msg::Net(Wire::Response(response(s.id, m, index, secret, s.cookie)))],
        Event::Complete { m, gone } => {
            let x = new_session(s, m.sender, initiator_keys(s.id, s.pending[m.receiver], m), true);
            seq![Msg::Net(Wire::Data(data(x, 0, seq![])))]
        },
        Event::Deliver { m } => seq![Msg::Tun(judge_data(s, m)->Ok_0)],
        Event::Refuse { m } => seq![Msg::Refused(objection(s, m)->0)],
        Event::Send { from } => {
            let x = s.sessions[s.current->0];
            seq![Msg::Net(Wire::Data(data(x, x.sent, plain(s, from))))]
        },
        _ => seq![],
    }
}

pub struct T;

impl LogProtocol for T {
    type State = State;
    type Label = Event;
    type Field = ();
    type Value = State;
    type Msg = Msg;
    type Mark = ();
    type Consts = ();

    open spec fn mark_expose(_m: ()) -> bool { false }
    open spec fn init() -> State { initial() }
    open spec fn init_ok(s: State, _c: ()) -> bool { s == initial() }
    open spec fn apply(_s: State, _f: (), v: State) -> State { v }
    open spec fn enabled(_s: State, e: Entry<T>) -> bool {
        match e {
            Entry::Recv(i, m) => i == 0 && m is In,
            Entry::Send(i, m) => i == 1 && !(m is In),
            Entry::Set(_, _) | Entry::Close(_) => true,
            _ => false,
        }
    }
    open spec fn action_holds(e: Event, s: State, t: State, _c: (), sent: Seq<Msg>) -> bool {
        can(s, e) && t == advance(s, e) && sent == outputs(s, e)
    }
    open spec fn next(s: State, t: State, _c: ()) -> bool {
        exists|e: Event| can(s, e) && t == #[trigger] advance(s, e)
    }
    proof fn lemma_init_ok(_c: ()) {}
    proof fn lemma_action_next(e: Event, s: State, t: State, _c: (), sent: Seq<Msg>) {}
}

impl LocalInv for T {
    /// Everything an action takes from outside is in the record that opens it.
    open spec fn label_compatible(e: Event, trigger: Option<Entry<T>>) -> bool { trigger == Some(Entry::<T>::Recv(0, Msg::In(inputs(e)))) }
    open spec fn dst_ok(e: Event, _trigger: Option<Entry<T>>, dst: int) -> bool { dst == 1 }
}

} // verus!
