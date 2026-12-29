// Drive the Verus-compiled port and the pinned upstream crate on the same calls, and compare every answer.
//
// Each run has two devices, `a` and `b`, that are peers, and is played in four worlds at once: both sides upstream's, both the port's,
// and the two mixed pairs. The worlds have the same static keys, the same generators for indices and jitter, the same steady clock, the
// same calls and the same messages, by their place in what was sent. Ephemeral keys differ (upstream draws them from the system), so a
// message is compared by its kind, its length and its integers, and its secret parts by what the other side makes of them.
// F1 changes which slot can send. See Run::step and Run::call for the exclusions
// and recovery.rs for the two cases checked against upstream alone.
use blake2::{Blake2s256, Blake2sMac, Digest};
use chacha20poly1305::{aead::{Aead, KeyInit, Payload}, XChaCha20Poly1305};
use gotatun_crypto::{aead, x25519 as x};
use gotatun_noise::{errors::WireGuardError as UpErr, index_table::IndexTable as UpTable, rate_limiter::RateLimiter, PresharedKey as UpPsk, TimerParams as UpParams, Tunn as UpTunn, TunnResult as UpResult};
use gotatun_packet::{Packet as UpPacket, WgKind as UpKind};
use hmac::{digest::{consts::U16, FixedOutput}, Mac, SimpleHmac};
use mock_instant::thread_local::MockClock;
use rand10::{rngs::StdRng, Rng as _, RngExt, SeedableRng};
use std::{collections::{BTreeMap, HashSet}, net::SocketAddr, sync::Arc, time::Duration};
mod scenarios;
mod paired;
use vstd::prelude::{nat, Ghost, Tracked};
use vstd::{seq::Seq, set::Set};
use wg_port::ports::wg as port;
use port::errors::WireGuardError as PErr;
use port::host::Host as _;
use port::packet as pp;
use port::run::{call, Got, Op};
use port::time::RangeInclusive as Range;
use port::tunn::{Tunn as PTunn, TunnResult as PResult};

/// A tracked argument of the port: nothing at run time.
fn erased<T>() -> Tracked<T> { Tracked::assume_new_fallback(|| unreachable!()) }
/// A ghost one.
fn ghost<T>() -> Ghost<T> { Ghost::assume_new_fallback(|| unreachable!()) }

// ---- the host: the same crates that upstream calls ----

struct Host;

impl port::host::Host for Host {
    // specification functions: never called
    fn clock(&self) -> nat { unreachable!() }
    fn looks(&self) -> nat { unreachable!() }
    fn drawn(&self) -> Seq<Seq<u8>> { unreachable!() }
    fn dates(&self) -> Seq<nat> { unreachable!() }

    fn now(&mut self) -> u128 { MockClock::time().as_nanos() }
    fn system_time(&mut self) -> u128 { std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() }
    fn random_secret(&mut self) -> [u8; 32] {
        let mut s = [0u8; 32];
        rand10::rand_core::UnwrapErr(rand10::rngs::SysRng).fill_bytes(&mut s);
        s
    }
    fn b2s_hash(data1: &[u8], data2: &[u8]) -> [u8; 32] {
        let mut h = Blake2s256::new();
        h.update(data1);
        h.update(data2);
        h.finalize().into()
    }
    fn b2s_hmac(key: &[u8], data1: &[u8]) -> [u8; 32] { Self::b2s_hmac2(key, data1, &[]) }
    fn b2s_hmac2(key: &[u8], data1: &[u8], data2: &[u8]) -> [u8; 32] {
        let mut h = <SimpleHmac<Blake2s256> as hmac::KeyInit>::new_from_slice(key).unwrap();
        Mac::update(&mut h, data1);
        Mac::update(&mut h, data2);
        h.finalize_fixed().into()
    }
    fn b2s_keyed_mac_16(key: &[u8], data1: &[u8]) -> [u8; 16] {
        let mut h = <Blake2sMac<U16> as hmac::KeyInit>::new_from_slice(key).unwrap();
        blake2::digest::Update::update(&mut h, data1);
        h.finalize_fixed().into()
    }
    fn x25519(secret: &[u8; 32], public: &[u8; 32]) -> [u8; 32] { x::StaticSecret::from(*secret).diffie_hellman(&x::PublicKey::from(*public)).to_bytes() }
    fn x25519_public(secret: &[u8; 32]) -> [u8; 32] { x::PublicKey::from(&x::StaticSecret::from(*secret)).to_bytes() }
    fn seal(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> Vec<u8> {
        let mut v = data.to_vec();
        cipher(key).seal_in_place_append_tag(aead::Nonce::assume_unique_for_key(nonce), aead::Aad::from(aad), &mut v).unwrap();
        assert_eq!(v.len(), data.len() + 16, "host contract: a tag's length");
        v
    }
    fn open(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> Option<Vec<u8>> {
        let mut v = data.to_vec();
        let n = cipher(key).open_in_place(aead::Nonce::assume_unique_for_key(nonce), aead::Aad::from(aad), &mut v).ok()?.len();
        v.truncate(n);
        assert_eq!(n + 16, data.len(), "host contract: a text's length");
        Some(v)
    }
    fn xopen(key: &[u8; 32], nonce: &[u8; 24], data: &[u8], aad: &[u8]) -> Option<Vec<u8>> {
        let v = XChaCha20Poly1305::new(&(*key).into()).decrypt(&(*nonce).into(), Payload { msg: data, aad }).ok()?;
        assert_eq!(v.len() + 16, data.len(), "host contract: a text's length");
        Some(v)
    }
}
fn cipher(key: &[u8; 32]) -> aead::LessSafeKey { aead::LessSafeKey::new(aead::UnboundKey::new(&aead::CHACHA20_POLY1305, key).unwrap()) }

struct Dice(StdRng);

impl port::host::Rng for Dice {
    // specification functions: never called
    fn misses(&self, _: Set<u32>) -> nat { unreachable!() }
    fn rolled(&self) -> Seq<u32> { unreachable!() }

    fn next_u32(&mut self) -> u32 { rand10::Rng::next_u32(&mut self.0) }
    fn exhausted(_: &HashSet<u32>) { panic!("all indices are in use") }
    fn random_range(&mut self, start: u128, end: u128) -> u128 {
        let d = self.0.random_range(span(start)..=span(end)).as_nanos();
        assert!(start <= d && d <= end, "host contract: a draw outside its range");
        d
    }
}
fn span(nanos: u128) -> Duration { Duration::from_nanos(nanos as u64) }

// ---- the wire: what `gotatun-packet` does, for the port's messages ----

fn port_kind(k: &UpKind) -> pp::WgKind {
    match k {
        UpKind::HandshakeInit(p) => {
            let b = bytes_of(k);
            pp::WgKind::HandshakeInit(pp::WgHandshakeInit {
                sender_idx: p.sender_idx.get(), unencrypted_ephemeral: p.unencrypted_ephemeral, encrypted_static: b[40..88].try_into().unwrap(),
                timestamp: b[88..116].try_into().unwrap(), mac1: b[116..132].try_into().unwrap(), mac2: b[132..].try_into().unwrap(),
            })
        }
        UpKind::HandshakeResp(p) => {
            let b = bytes_of(k);
            pp::WgKind::HandshakeResp(pp::WgHandshakeResp {
                sender_idx: p.sender_idx.get(), receiver_idx: p.receiver_idx.get(), unencrypted_ephemeral: p.unencrypted_ephemeral,
                encrypted_nothing: b[44..60].try_into().unwrap(), mac1: b[60..76].try_into().unwrap(), mac2: b[76..].try_into().unwrap(),
            })
        }
        UpKind::CookieReply(p) => {
            let b = bytes_of(k);
            pp::WgKind::CookieReply(pp::WgCookieReply { receiver_idx: p.receiver_idx.get(), nonce: p.nonce, encrypted_cookie: b[32..].try_into().unwrap() })
        }
        UpKind::Data(p) => {
            let b = bytes_of(k);
            pp::WgKind::Data(pp::WgData {
                header: pp::WgDataHeader { receiver_idx: p.header.receiver_idx.get(), counter: p.header.counter.get() },
                encrypted_encapsulated_packet_and_tag: b[16..].to_vec(),
            })
        }
    }
}
fn bytes_of(k: &UpKind) -> &[u8] {
    use zerocopy::IntoBytes;
    match k {
        UpKind::HandshakeInit(p) => p.as_bytes(),
        UpKind::HandshakeResp(p) => p.as_bytes(),
        UpKind::CookieReply(p) => p.as_bytes(),
        UpKind::Data(p) => p.as_bytes(),
    }
}
fn port_bytes(k: &pp::WgKind) -> Vec<u8> {
    match k {
        pp::WgKind::HandshakeInit(p) => {
            [&[1, 0, 0, 0][..], &p.sender_idx.to_le_bytes(), &p.unencrypted_ephemeral, &p.encrypted_static, &p.timestamp, &p.mac1, &p.mac2].concat()
        }
        pp::WgKind::HandshakeResp(p) => {
            [&[2, 0, 0, 0][..], &p.sender_idx.to_le_bytes(), &p.receiver_idx.to_le_bytes(), &p.unencrypted_ephemeral, &p.encrypted_nothing, &p.mac1, &p.mac2].concat()
        }
        pp::WgKind::CookieReply(p) => [&[3, 0, 0, 0][..], &p.receiver_idx.to_le_bytes(), &p.nonce, &p.encrypted_cookie].concat(),
        pp::WgKind::Data(p) => [&[4, 0, 0, 0][..], &p.header.receiver_idx.to_le_bytes(), &p.header.counter.to_le_bytes(), &p.encrypted_encapsulated_packet_and_tag].concat(),
    }
}

// ---- one tunnel, of either side ----

/// What a call gives, without what the ephemeral keys change.
#[derive(Clone, Debug, PartialEq)]
enum Answer {
    Nothing,
    Failed(String),
    Text(Vec<u8>),
    Unsent(Vec<u8>),
    /// Kind, length, sender's index, receiver's index, counter, and whether there is a `mac2`.
    Message(u8, usize, Option<u32>, Option<u32>, Option<u64>, bool),
}

/// What every caller can ask a tunnel.
#[derive(Debug, PartialEq)]
struct Asked { since: Option<Duration>, tx: usize, rx: usize, rtt: Option<u32>, active: bool, expired: bool, keepalive: Option<u16>, psk: Option<[u8; 32]>, params: [u128; 8] }

/// A call, as both sides take it.
#[derive(Clone, Debug)]
enum Call { Out(Vec<u8>, u16), Raw(Vec<u8>), Queued(u16), Timers, Initiate(bool), Reset, Key([u8; 32]), Psk(Option<[u8; 32]>), Keepalive(Option<u16>), Params([u128; 8]) }

#[derive(Clone, Copy, Debug, PartialEq)]
enum Source { Tunnel(&'static str), Host }

impl Call {
    fn entry(&self) -> Source {
        Source::Tunnel(match self {
            Self::Out(..) => "handle_outgoing_packet",
            Self::Raw(_) => "encapsulate_with_session",
            Self::Queued(_) => "next_queued_packet",
            Self::Timers => "update_timers",
            Self::Initiate(_) => "format_handshake_initiation",
            Self::Reset => "reset",
            Self::Key(_) => "set_static_private",
            Self::Psk(_) => "set_preshared_key",
            Self::Keepalive(_) => "set_persistent_keepalive",
            Self::Params(_) => "dangerously_set_timer_params",
        })
    }
}

enum Tunnel { Up(UpTunn<StdRng>, UpTable), Port(PTunn<Dice>, port::index_table::IndexTable<Dice>) }

struct Setup { secret: [u8; 32], peer: [u8; 32], psk: Option<[u8; 32]>, keepalive: Option<u16>, seed: u64 }

fn up_err(e: UpErr) -> String { format!("{e:?}") }
fn port_err(e: PErr) -> String {
    match e {
        PErr::DestinationBufferTooSmall => "DestinationBufferTooSmall", PErr::IncorrectPacketLength => "IncorrectPacketLength",
        PErr::UnexpectedPacket => "UnexpectedPacket", PErr::WrongPacketType => "WrongPacketType", PErr::WrongIndex => "WrongIndex", PErr::WrongKey => "WrongKey",
        PErr::InvalidTai64nTimestamp => "InvalidTai64nTimestamp", PErr::WrongTai64nTimestamp => "WrongTai64nTimestamp", PErr::InvalidMac => "InvalidMac",
        PErr::InvalidAeadTag => "InvalidAeadTag", PErr::InvalidCounter => "InvalidCounter", PErr::DuplicateCounter => "DuplicateCounter",
        PErr::InvalidPacket => "InvalidPacket", PErr::NoCurrentSession => "NoCurrentSession", PErr::LockFailed => "LockFailed",
        PErr::ConnectionExpired => "ConnectionExpired",
    }.into()
}
fn message(b: &[u8]) -> Answer {
    let at = |i: usize| Some(u32::from_le_bytes(b[i..i + 4].try_into().unwrap()));
    let some = |v: &[u8]| v.iter().any(|&x| x != 0);
    match b[0] {
        1 => Answer::Message(1, b.len(), at(4), None, None, some(&b[132..])),
        2 => Answer::Message(2, b.len(), at(4), at(8), None, some(&b[76..])),
        3 => Answer::Message(3, b.len(), None, at(4), None, false),
        _ => Answer::Message(4, b.len(), None, at(4), Some(u64::from_le_bytes(b[8..16].try_into().unwrap())), false),
    }
}
type Reply = (Answer, Option<Vec<u8>>);
fn sent(b: Option<Vec<u8>>) -> Reply { match b { Some(b) => (message(&b), Some(b)), None => (Answer::Nothing, None) } }
fn up_sent(k: Option<UpKind>) -> Reply { sent(k.map(|k| bytes_of(&k).to_vec())) }
fn port_sent(k: Option<pp::WgKind>) -> Reply { sent(k.map(|k| port_bytes(&k))) }
fn up_range(a: u128, b: u128) -> core::ops::RangeInclusive<Duration> { span(a)..=span(b) }

impl Tunnel {
    fn new(up: bool, s: &Setup, limiter: &Arc<RateLimiter>) -> Tunnel {
        let (table, jitter) = (StdRng::seed_from_u64(s.seed), StdRng::seed_from_u64(s.seed + 1));
        if up {
            let table = UpTable::from_rng(table);
            Tunnel::Up(UpTunn::new_with_rng(s.secret.into(), s.peer.into(), s.psk.map(UpPsk::from), s.keepalive, table.clone(), limiter.clone(), jitter), table)
        } else {
            let table = port::index_table::IndexTable::from_rng(Dice(table), ghost()).0;
            let (secret, peer) = (port::x25519::StaticSecret(s.secret), port::x25519::PublicKey(s.peer));
            Tunnel::Port(PTunn::new_with_rng(secret, peer, s.psk.map(port::psk::PresharedKey::new), s.keepalive, table.clone(), Dice(jitter), &mut Host, erased()), table)
        }
    }

    fn call(&mut self, c: &Call, limiter: &mut Arc<RateLimiter>) -> Reply {
        match self {
            Tunnel::Up(t, _) => match c.clone() {
                Call::Out(p, mtu) => up_sent(t.handle_outgoing_packet(UpPacket::copy_from(&p[..]), || mtu)),
                Call::Raw(p) => match t.encapsulate_with_session(UpPacket::copy_from(&p[..])) { Ok(p) => up_sent(Some(p.into())), Err(p) => (Answer::Unsent(p.to_vec()), None) },
                Call::Queued(mtu) => { let k = t.get_queued_packets(|| mtu).next(); up_sent(k) }
                Call::Timers => match t.update_timers() { Ok(k) => up_sent(k), Err(e) => (Answer::Failed(up_err(e)), None) },
                Call::Initiate(force) => up_sent(t.format_handshake_initiation(force).map(Into::into)),
                Call::Reset => { t.reset(); (Answer::Nothing, None) }
                Call::Key(k) => { let k = x::StaticSecret::from(k); let public = x::PublicKey::from(&k); t.set_static_private(k, public, limiter.clone()); (Answer::Nothing, None) }
                Call::Psk(k) => { t.set_preshared_key(k.map(UpPsk::from)); (Answer::Nothing, None) }
                Call::Keepalive(k) => { t.set_persistent_keepalive(k); (Answer::Nothing, None) }
                Call::Params(p) => {
                    t.dangerously_set_timer_params(UpParams { keepalive_timeout: up_range(p[0], p[1]), new_handshake_timeout: up_range(p[2], p[3]), rekey_timeout: up_range(p[4], p[5]), rekey_after_time: up_range(p[6], p[7]) });
                    (Answer::Nothing, None)
                }
            },
            Tunnel::Port(t, _) => {
                let range = |a, b| Range { start: a, end: b };
                let op = match c.clone() {
                    Call::Out(p, mtu) => Op::Outgoing { packet: pp::Packet { buf: p }, mtu },
                    Call::Raw(p) => Op::Raw(pp::Packet { buf: p }),
                    Call::Queued(mtu) => Op::Queued { mtu },
                    Call::Timers => Op::Timers,
                    Call::Initiate(force) => Op::Initiate { force },
                    Call::Reset => Op::Reset,
                    Call::Key(k) => Op::SetKey(port::x25519::StaticSecret(k)),
                    Call::Psk(k) => Op::SetPsk(k.map(port::psk::PresharedKey::new)),
                    Call::Keepalive(k) => Op::SetKeepalive(k),
                    Call::Params(p) => Op::SetParams(port::timers::TimerParams { keepalive_timeout: range(p[0], p[1]), new_handshake_timeout: range(p[2], p[3]), rekey_timeout: range(p[4], p[5]), rekey_after_time: range(p[6], p[7]) }),
                };
                match call(t, op, &mut Host) {
                    Got::Sent(k) => port_sent(k),
                    Got::Unsent(p) => (Answer::Unsent(p.buf), None),
                    // upstream's `update_timers` also lets the rate limiter count anew, which is the host's here
                    Got::Ran(r) => { limiter.try_reset_count(); match r { Ok(k) => port_sent(k), Err(e) => (Answer::Failed(port_err(e)), None) } }
                    Got::Nothing => (Answer::Nothing, None),
                    Got::Handled(_) => unreachable!(),
                }
            }
        }
    }

    fn incoming(&mut self, k: UpKind) -> Reply {
        match self {
            Tunnel::Up(t, _) => match t.handle_incoming_packet(k) {
                UpResult::Done => (Answer::Nothing, None),
                UpResult::Err(e) => (Answer::Failed(up_err(e)), None),
                UpResult::WriteToNetwork(k) => up_sent(Some(k)),
                UpResult::WriteToTunnel(p) => (Answer::Text(p.to_vec()), None),
            },
            Tunnel::Port(t, _) => match call(t, Op::Incoming(port_kind(&k)), &mut Host) {
                Got::Handled(PResult::Done) => (Answer::Nothing, None),
                Got::Handled(PResult::Err(e)) => (Answer::Failed(port_err(e)), None),
                Got::Handled(PResult::WriteToNetwork(k)) => port_sent(Some(k)),
                Got::Handled(PResult::WriteToTunnel(p)) => (Answer::Text(p.buf), None),
                _ => unreachable!(),
            },
        }
    }

    fn receive(&mut self, b: &[u8], limited: bool, limiter: &RateLimiter) -> Option<(Source, Reply)> {
        let p = UpPacket::copy_from(b);
        let from = SocketAddr::from((std::net::Ipv4Addr::LOCALHOST, 51820));
        let decoded = if limited { limiter.verify_packet(from, p) } else { p.try_into_wg().map_err(|_| UpResult::Done) };
        match decoded {
            Ok(k) => Some((Source::Tunnel("handle_incoming_packet"), self.incoming(k))),
            Err(UpResult::WriteToNetwork(k)) => Some((Source::Host, up_sent(Some(k)))),
            Err(UpResult::Err(e)) => Some((Source::Host, (Answer::Failed(up_err(e)), None))),
            Err(_) => None,
        }
    }

    fn ask(&self) -> Asked {
        match self {
            Tunnel::Up(t, _) => {
                let ((since, tx, rx, _, rtt), p) = (t.stats(), t.timer_params());
                let ends = |r: &core::ops::RangeInclusive<Duration>| [r.start().as_nanos(), r.end().as_nanos()];
                assert_eq!(since, t.time_since_last_handshake());
                Asked { since, tx, rx, rtt, active: t.has_active_session(), expired: t.is_expired(), keepalive: t.persistent_keepalive(), psk: t.preshared_key().map(|k| *k.as_bytes()),
                    params: [ends(&p.keepalive_timeout), ends(&p.new_handshake_timeout), ends(&p.rekey_timeout), ends(&p.rekey_after_time)].concat().try_into().unwrap() }
            }
            Tunnel::Port(t, _) => {
                let ((since, tx, rx, rtt), p) = (t.stats(&mut Host), t.timer_params());
                let ends = |r: &Range| [r.start, r.end];
                assert_eq!(since, t.time_since_last_handshake(&mut Host));
                Asked { since: since.map(span), tx, rx, rtt, active: t.has_active_session(&mut Host), expired: t.is_expired(), keepalive: t.persistent_keepalive(), psk: t.preshared_key().map(|k| *k.as_bytes()),
                    params: [ends(&p.keepalive_timeout), ends(&p.new_handshake_timeout), ends(&p.rekey_timeout), ends(&p.rekey_after_time)].concat().try_into().unwrap() }
            }
        }
    }

    fn in_use(&self, k: u32) -> bool { match self { Tunnel::Up(_, t) => t.in_use(k), Tunnel::Port(_, t) => t.in_use(k, erased(), erased()) } }
}

// ---- the worlds ----

struct World { tunnels: [Tunnel; 2], limiters: [Arc<RateLimiter>; 2], sent: Vec<(usize, Vec<u8>)> }

#[derive(Default, Debug)]
struct Seen {
    calls: u64, runs: u64, entries: BTreeMap<&'static str, u64>, queries: u64, index_queries: u64,
    texts: u64, data: u64, inits: u64, responses: u64, with_cookie: u64, errors: BTreeMap<String, u64>,
    host_cookies: u64, host_errors: BTreeMap<String, u64>, host_drops: u64,
    left_out_calls: u64, left_out_runs: u64, longest: u64,
}

impl Seen {
    fn add(&mut self, o: Seen) {
        for (a, b) in [(&mut self.calls, o.calls), (&mut self.runs, o.runs), (&mut self.texts, o.texts), (&mut self.data, o.data), (&mut self.inits, o.inits), (&mut self.responses, o.responses),
            (&mut self.host_cookies, o.host_cookies), (&mut self.host_drops, o.host_drops), (&mut self.queries, o.queries), (&mut self.index_queries, o.index_queries),
            (&mut self.with_cookie, o.with_cookie), (&mut self.left_out_calls, o.left_out_calls), (&mut self.left_out_runs, o.left_out_runs)] { *a += b; }
        for (e, k) in o.entries { *self.entries.entry(e).or_default() += k; }
        for (e, k) in o.host_errors { *self.host_errors.entry(e).or_default() += k; }
        for (e, k) in o.errors { *self.errors.entry(e).or_default() += k; }
        self.longest = self.longest.max(o.longest);
    }
}

struct Pick(u64);
impl Pick {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn bytes32(&mut self) -> [u8; 32] { let mut b = [0u8; 32]; for c in b.chunks_mut(8) { c.copy_from_slice(&self.next().to_le_bytes()); } b }
    fn packet(&mut self, most: u64) -> Vec<u8> { let n = self.below(most + 1); (0..n).map(|_| self.next() as u8).collect() }
}

struct Run { worlds: Vec<World>, f1: [Option<usize>; 2], indices: Vec<(usize, u32)>, over: bool }

impl Run {
    fn port(&self, side: usize) -> &PTunn<Dice> { match &self.worlds[1].tunnels[side] { Tunnel::Port(t, _) => t, _ => unreachable!() } }

    /// Upstream can already send on a session that the port stored off the
    /// current slot. While that slot is occupied and noncurrent, omit the
    /// query bundle and calls that may send (outgoing, raw, queue and timers).
    /// Keep comparing incoming replies and index lookups.
    fn f1_call(&self, side: usize) -> bool { self.f1[side].is_some_and(|slot| self.port(side).current % 8 != slot && self.port(side).sessions[slot].is_some()) }

    /// The same step in every world, with the answers compared.
    fn step(&mut self, side: usize, what: &str, seen: &mut Seen, f: impl Fn(&mut World) -> Option<(Source, Reply)>) {
        let (current, counter) = (self.port(side).current % 8, self.port(side).session_counter);
        let empty = self.port(side).sessions[current].is_none();
        let replies: Vec<_> = self.worlds.iter_mut().map(&f).collect();
        // F1 skips the current slot. If occupied, upstream may evict a live
        // session that the port keeps. Stop before comparing this step, since
        // even index ownership can differ. Otherwise track the alternate slot.
        if self.port(side).session_counter != counter && counter % 8 == current {
            if empty { self.f1[side] = Some((counter + 1) % 8); } else { self.over = true; seen.left_out_runs += 1; return; }
        }
        let first = replies[0].as_ref().map(|(src, (a, _))| (*src, a));
        for (w, r) in replies.iter().enumerate() {
            assert_eq!(r.as_ref().map(|(src, (a, _))| (*src, a)), first, "world {w} after {what} on side {side}");
        }
        let Some((src, answer)) = first else { seen.host_drops += 1; return };
        if let Source::Tunnel(entry) = src {
            *seen.entries.entry(entry).or_default() += 1;
            seen.calls += 1;
        }
        match (src, answer) {
            (Source::Host, Answer::Message(3, ..)) => seen.host_cookies += 1,
            (Source::Host, Answer::Failed(e)) => *seen.host_errors.entry(e.clone()).or_default() += 1,
            (Source::Host, _) => panic!("unexpected host reply"),
            (_, Answer::Failed(e)) => *seen.errors.entry(e.clone()).or_default() += 1,
            (_, Answer::Text(_)) => seen.texts += 1,
            (_, Answer::Message(k, _, from, _, _, cookie)) => {
                match k { 1 => seen.inits += 1, 2 => seen.responses += 1, 4 => seen.data += 1, _ => unreachable!() }
                if *cookie { seen.with_cookie += 1; }
                if let Some(k) = from { self.indices.push((side, *k)); }
            }
            _ => {}
        }
        for (w, r) in self.worlds.iter_mut().zip(replies) { if let Some((_, (_, Some(b)))) = r { w.sent.push((side, b)); } }
        if !self.f1_call(side) {
            seen.queries += 1;
            let first = self.worlds[0].tunnels[side].ask();
            for (w, x) in self.worlds.iter().enumerate() { assert_eq!(x.tunnels[side].ask(), first, "world {w} after {what} on side {side}"); }
        }
        for &(s, k) in self.indices.iter().rev().take(24) {
            seen.index_queries += 1;
            let first = self.worlds[0].tunnels[s].in_use(k);
            for (w, x) in self.worlds.iter().enumerate() { assert_eq!(x.tunnels[s].in_use(k), first, "world {w}, index {k} of side {s} after {what}"); }
        }
    }

    fn call(&mut self, side: usize, c: Call, seen: &mut Seen) {
        if self.over { return; }
        if matches!(c, Call::Out(..) | Call::Raw(_) | Call::Queued(_) | Call::Timers) && self.f1_call(side) { seen.left_out_calls += 1; return; }
        self.step(side, &format!("{c:?}"), seen, |w| Some((c.entry(), w.tunnels[side].call(&c, &mut w.limiters[side]))));
    }

    /// Message `i` of those sent arrives at the other side, with one bit changed or not, past the device's rate limiter or not.
    fn deliver(&mut self, i: usize, flip: Option<u64>, limited: bool, seen: &mut Seen) {
        if self.over { return; }
        let side = 1 - self.worlds[0].sent[i].0;
        self.step(side, &format!("message {i} {flip:?}"), seen, |w| {
            let mut b = w.sent[i].1.clone();
            if let Some(f) = flip { let n = b.len() as u64 * 8; b[(f % n / 8) as usize] ^= 1 << (f % 8); }
            w.tunnels[side].receive(&b, limited, &w.limiters[side])
        });
    }
}

fn run(r: &mut Pick, seen: &mut Seen, long: bool) {
    let secrets = [r.bytes32(), r.bytes32()];
    let shared = if r.below(3) == 0 { Some(r.bytes32()) } else { None };
    let setups: Vec<Setup> = (0..2).map(|i| Setup {
        secret: secrets[i], peer: Host::x25519_public(&secrets[1 - i]), psk: shared, seed: r.next() >> 1,
        keepalive: match r.below(6) { 0 => Some(0), 1 | 2 => Some(5 + r.below(30) as u16), _ => None },
    }).collect();
    let limit = if long { 1 << 30 } else { [1 << 30, 1, 3][r.below(3) as usize] };
    let worlds = [[true, true], [false, false], [true, false], [false, true]].iter().map(|up| {
        let limiters = [0, 1].map(|i| Arc::new(RateLimiter::new(&x::PublicKey::from(&x::StaticSecret::from(secrets[i])), limit)));
        World { tunnels: [0, 1].map(|i| Tunnel::new(up[i], &setups[i], &limiters[i])), limiters, sent: vec![] }
    }).collect();
    let mut run = Run { worlds, f1: [None, None], indices: vec![], over: false };
    seen.runs += 1;
    let calls = seen.calls;
    if long {
        // one session and more messages than its window holds, that arrive late, twice or never
        run.call(0, Call::Initiate(false), seen);
        for i in 0..2 { run.deliver(i, None, true, seen); }
        run.deliver(2, None, true, seen);
        let at = run.worlds[0].sent.len();
        for i in 0..9200u64 { run.call((i % 16 == 0) as usize, Call::Raw(r.packet(24)), seen); }
        let n = run.worlds[0].sent.len() - at;
        for i in 0..2 * n {
            let i = match r.below(8) { 0 => r.below(n as u64) as usize, 1 => (i / 2 + r.below(200) as usize).min(n - 1), _ => i / 2 };
            run.deliver(at + i, None, true, seen);
        }
        for i in 0..200 { run.deliver(at + (n - 9000 + i * 2).min(n - 1), None, true, seen); }
    }
    for _ in 0..40 + r.below(160) {
        if run.over { break; }
        let side = r.below(2) as usize;
        let n = run.worlds[0].sent.len() as u64;
        match r.below(100) {
            0..=44 if n > 0 => {
                let i = if r.below(4) == 0 { r.below(n) } else { n - 1 - r.below(n.min(3)) };
                let flip = if r.below(10) == 0 { Some(r.next()) } else { None };
                run.deliver(i as usize, flip, r.below(4) != 0, seen);
            }
            0..=62 => { let most = if r.below(12) == 0 { 1500 } else { 70 }; run.call(side, Call::Out(r.packet(most), [1420, 1280, 40, 0][r.below(4).min(3) as usize]), seen) }
            63..=64 => { let p = r.packet(40); run.call(side, Call::Raw(p), seen) }
            65..=72 => run.call(side, Call::Queued(1420), seen),
            73..=82 => run.call(side, Call::Timers, seen),
            83..=84 => {
                // a handshake in one go, the last message of it lost at times
                run.call(side, Call::Initiate(true), seen);
                for _ in 0..2 + r.below(2) { if run.worlds[0].sent.len() as u64 > n { run.deliver(run.worlds[0].sent.len() - 1, None, false, seen); } }
            }
            85..=87 => { let force = r.below(2) == 0; run.call(side, Call::Initiate(force), seen) }
            88..=96 => {
                let ms = [1, 40, 400, 1_000, 4_990, 5_200, 9_990, 15_100, 26_000, 61_000, 119_900, 180_100, 541_000][(r.below(13) * r.below(13) / 12) as usize];
                MockClock::advance(Duration::from_millis(ms) + Duration::from_nanos(r.below(1000)));
                for side in 0..2 { if r.below(3) != 0 { run.call(side, Call::Timers, seen); } }
            }
            97 => if r.below(4) == 0 { run.call(side, Call::Reset, seen) },
            98 => match r.below(4) {
                0 => { let k = if r.below(3) == 0 { r.bytes32() } else { secrets[side] }; run.call(side, Call::Key(k), seen) }
                1 => { let k = r.bytes32(); run.call(0, Call::Psk(Some(k)), seen); if r.below(4) != 0 { run.call(1, Call::Psk(Some(k)), seen); } }
                2 => { run.call(0, Call::Psk(None), seen); run.call(1, Call::Psk(None), seen) }
                _ => {}
            },
            _ => match r.below(3) {
                0 => { let k = [None, Some(0), Some(7), Some(25)][r.below(4) as usize]; run.call(side, Call::Keepalive(k), seen) }
                1 => {
                    let p: Vec<u128> = (0..4).flat_map(|_| { let a = r.below(30_000_000_000) as u128; [a, a + r.below(5_000_000_000) as u128] }).collect();
                    run.call(side, Call::Params(p.try_into().unwrap()), seen)
                }
                _ => {}
            },
        }
    }
    seen.longest = seen.longest.max(seen.calls - calls);
}

fn main() {
    paired::check();
    let n: u64 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(20_000);
    // the clock that a test sets is its thread's
    let parts: Vec<_> = (0..8u64).map(|k| std::thread::spawn(move || {
        let mut seen = Seen::default();
        for i in (k..n).step_by(8) { run(&mut Pick(0x5cd4_1ce4 + i * 0x1_0000_0001), &mut seen, i % 2_000 < 8); }
        seen
    })).collect();
    let mut seen = Seen::default();
    for p in parts { seen.add(p.join().expect("a run found a difference")); }
    println!("{seen:?}");
    assert_eq!(seen.entries.len(), 11);
    assert_eq!(seen.entries.values().sum::<u64>(), seen.calls);
    for (what, k) in [("texts", seen.texts), ("data", seen.data), ("initiations", seen.inits), ("responses", seen.responses), ("host cookies", seen.host_cookies), ("messages with a cookie", seen.with_cookie)] {
        assert!(k > 0, "no {what}");
    }
    assert!(seen.host_errors.contains_key("InvalidMac"));
    for e in ["UnexpectedPacket", "WrongIndex", "WrongTai64nTimestamp", "InvalidAeadTag", "InvalidCounter", "DuplicateCounter", "NoCurrentSession", "ConnectionExpired"] {
        assert!(seen.errors.contains_key(e), "no {e}");
    }
    println!("host only: {} replies, {} drops", seen.host_cookies + seen.host_errors.values().sum::<u64>(), seen.host_drops);
    println!("upstream and the port agree on {} tunnel calls in {} random runs; F1 slot selection: {} calls left out, {} runs left before their end", seen.calls, seen.runs, seen.left_out_calls, seen.left_out_runs);
}
