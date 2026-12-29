//! The four messages (sections 5.4.2, 5.4.3, 5.4.6, 5.4.7), as their fields. How fields become octets matters only under the MACs.
use vstd::prelude::*;
use vstd::bytes::{spec_u32_to_le_bytes, spec_u64_to_le_bytes};
use super::crypto::*;

verus! {

pub struct Initiation { pub sender: u32, pub ephemeral: Bytes, pub statik: Bytes, pub stamp: Bytes, pub mac1: Bytes, pub mac2: Bytes }
pub struct Response { pub sender: u32, pub receiver: u32, pub ephemeral: Bytes, pub empty: Bytes, pub mac1: Bytes, pub mac2: Bytes }
pub struct CookieReply { pub receiver: u32, pub nonce: Bytes, pub cookie: Bytes }
pub struct Data { pub receiver: u32, pub counter: u64, pub packet: Bytes }

pub enum Wire { Initiation(Initiation), Response(Response), CookieReply(CookieReply), Data(Data) }

/// "msg-alpha represents all bytes of msg prior to msg.mac1"
pub open spec fn initiation_alpha(m: Initiation) -> Bytes {
    seq![1u8, 0, 0, 0] + spec_u32_to_le_bytes(m.sender) + m.ephemeral + m.statik + m.stamp
}
pub open spec fn response_alpha(m: Response) -> Bytes {
    seq![2u8, 0, 0, 0] + spec_u32_to_le_bytes(m.sender) + spec_u32_to_le_bytes(m.receiver) + m.ephemeral + m.empty
}

/// "msg.mac1 := Mac(Hash(Label-Mac1 || S-pub-m'), msg-alpha)"
pub open spec fn mac1_of(peer: Bytes, alpha: Bytes) -> Bytes { mac(hash(label_mac1() + peer), alpha) }

/// "msg.mac2 := Mac(Lm, msg-beta)", or zeros when there is no cookie; "msg-beta represents all bytes of msg prior to msg.mac2"
pub open spec fn mac2_of(cookie: Option<Bytes>, beta: Bytes) -> Bytes {
    match cookie { Some(l) => mac(l, beta), None => zeros(16) }
}

pub open spec fn with_macs_first(m: Initiation, peer: Bytes, cookie: Option<Bytes>) -> Initiation {
    let mac1 = mac1_of(peer, initiation_alpha(m));
    Initiation { mac1, mac2: mac2_of(cookie, initiation_alpha(m) + mac1), ..m }
}
pub open spec fn with_macs_second(m: Response, peer: Bytes, cookie: Option<Bytes>) -> Response {
    let mac1 = mac1_of(peer, response_alpha(m));
    Response { mac1, mac2: mac2_of(cookie, response_alpha(m) + mac1), ..m }
}

// ---- the first message ----

/// The first message of a handshake begun with the ephemeral private key `secret` at the time `ns`.
pub open spec fn initiation(id: Identity, index: u32, secret: Bytes, ns: nat, cookie: Option<Bytes>) -> Initiation {
    let e = public_of(secret);
    let (es, ss) = (dh(secret, id.peer), dh(id.secret, id.peer));
    let statik = aead(static_key(e, es), 0, id.public, static_auth(id.peer, e));
    let stamp = aead(stamp_key(e, es, ss), 0, tai64n(ns), stamp_auth(id.peer, e, statik));
    with_macs_first(Initiation { sender: index, ephemeral: e, statik, stamp, mac1: seq![], mac2: seq![] }, id.peer, cookie)
}

/// What its sender remembers of it.
pub open spec fn initiated(id: Identity, secret: Bytes, m: Initiation) -> Transcript {
    after_first(id.peer, m.ephemeral, dh(secret, id.peer), dh(id.secret, id.peer), m.statik, m.stamp)
}

/// Why a message is not taken.
pub enum Why {
    /// Its tag does not verify.
    Forged,
    /// An initiation of somebody else.
    WrongKey,
    /// An initiation whose timestamp is not greater than all before it.
    Replayed,
    /// A response to no initiation of ours, or a cookie for no message of ours.
    Unexpected,
    WrongIndex,
    Malformed,
    /// Data for no session.
    NoSession,
    /// Data with a counter that no session may reach.
    Spent,
    /// Data too far behind the greatest counter to tell whether it is a repetition.
    TooOld,
    Repeated,
}

/// The initiator's public key, as the first message carries it.
pub open spec fn sender_of(id: Identity, m: Initiation) -> Option<Bytes> {
    open(static_key(m.ephemeral, dh(id.secret, m.ephemeral)), nonce(0), m.statik, static_auth(id.public, m.ephemeral))
}

/// The timestamp it carries.
pub open spec fn stamp_of(id: Identity, m: Initiation) -> Option<Bytes> {
    open(stamp_key(m.ephemeral, dh(id.secret, m.ephemeral), dh(id.secret, id.peer)), nonce(0), m.stamp,
        stamp_auth(id.public, m.ephemeral, m.statik))
}

/// Section 5.1: "The responder keeps track of the greatest timestamp received per peer and discards packets containing timestamps less than
/// or equal to it."
pub open spec fn judge_initiation(id: Identity, latest: nat, m: Initiation) -> Result<nat, Why> {
    match sender_of(id, m) {
        None => Err(Why::Forged),
        Some(p) => if p != id.peer { Err(Why::WrongKey) } else {
            match stamp_of(id, m) {
                None => Err(Why::Forged),
                Some(t) => if number(t) <= latest { Err(Why::Replayed) } else { Ok(number(t)) },
            }
        },
    }
}

pub open spec fn responded(id: Identity, m: Initiation) -> Transcript {
    after_first(id.public, m.ephemeral, dh(id.secret, m.ephemeral), dh(id.secret, id.peer), m.statik, m.stamp)
}

// ---- the second message ----

/// The response to `m`, made with the ephemeral private key `secret`.
pub open spec fn response(id: Identity, m: Initiation, index: u32, secret: Bytes, cookie: Option<Bytes>) -> Response {
    let e = public_of(secret);
    let t = responded(id, m);
    let (ee, se) = (dh(secret, m.ephemeral), dh(secret, id.peer));
    let empty = aead(empty_key(t, e, ee, se, id.psk), 0, seq![], empty_auth(t, e, ee, se, id.psk));
    with_macs_second(Response { sender: index, receiver: m.sender, ephemeral: e, empty, mac1: seq![], mac2: seq![] }, id.peer, cookie)
}

/// The responder's keys: what it receives under, and what it sends under.
pub open spec fn responder_keys(id: Identity, m: Initiation, secret: Bytes) -> (Bytes, Bytes) {
    let e = public_of(secret);
    let t = responded(id, m);
    let (ee, se) = (dh(secret, m.ephemeral), dh(secret, id.peer));
    (initiator_sends(t, e, ee, se, id.psk), responder_sends(t, e, ee, se, id.psk))
}

/// The initiation that a response answers: its ephemeral private key and its transcript.
pub struct Pending { pub secret: Bytes, pub at: Transcript }

pub open spec fn judge_response(id: Identity, p: Pending, m: Response) -> Result<(), Why> {
    let (ee, se) = (dh(p.secret, m.ephemeral), dh(id.secret, m.ephemeral));
    match open(empty_key(p.at, m.ephemeral, ee, se, id.psk), nonce(0), m.empty, empty_auth(p.at, m.ephemeral, ee, se, id.psk)) {
        None => Err(Why::Forged),
        Some(_) => Ok(()),
    }
}

/// The initiator's keys: what it receives under, and what it sends under.
pub open spec fn initiator_keys(id: Identity, p: Pending, m: Response) -> (Bytes, Bytes) {
    let (ee, se) = (dh(p.secret, m.ephemeral), dh(id.secret, m.ephemeral));
    (responder_sends(p.at, m.ephemeral, ee, se, id.psk), initiator_sends(p.at, m.ephemeral, ee, se, id.psk))
}

// ---- the cookie (5.4.7) ----

/// `asked` is the index and the mac1 of the last handshake message sent.
pub open spec fn judge_cookie(id: Identity, asked: Option<(u32, Bytes)>, m: CookieReply) -> Result<Bytes, Why> {
    match asked {
        None => Err(Why::Unexpected),
        Some((index, mac1)) => if m.receiver != index { Err(Why::WrongIndex) } else {
            match xopen(hash(label_cookie() + id.peer), m.nonce, m.cookie, mac1) {
                None => Err(Why::Forged),
                Some(c) => if c.len() != 16 { Err(Why::Malformed) } else { Ok(c) },
            }
        },
    }
}

// ---- transport data (5.4.6) ----

/// "P := P || 0^(16 ceil(|P|/16) - |P|)", though "that zero padding should never increase the UDP packet size beyond the maximum
/// transmission unit length".
pub open spec fn pad(p: Bytes, mtu: nat) -> Bytes {
    let full = if p.len() % 16 == 0 { p.len() as int } else { p.len() + (16 - p.len() % 16) };
    let len = if full <= mtu { full } else if p.len() <= mtu { mtu as int } else { p.len() as int };
    p + zeros((len - p.len()) as nat)
}

} // verus!
