// Deterministic schedules supplement the random runs. Compare the same fields
// as Run::step, including the plaintext and the queries after each operation.
use super::*;
use scenarios::{Arrival, End};
use std::{cell::RefCell, rc::Rc};

#[derive(Debug, PartialEq)]
struct Observation {
    side: usize,
    source: Source,
    answer: Answer,
    queries: Asked,
    f1: bool,
}

type Trace = Rc<RefCell<Vec<Observation>>>;

struct Endpoint {
    side: usize,
    tunnel: Tunnel,
    limiter: Arc<RateLimiter>,
    trace: Trace,
    f1: Option<usize>,
}

fn pair(up: bool, limit: u64, trace: &Trace) -> (Endpoint, Endpoint) {
    let keys = [[0x11; 32], [0x22; 32]];
    let end = |side: usize, limit| {
        let setup = Setup {
            secret: keys[side], peer: Host::x25519_public(&keys[1 - side]),
            seed: side as u64, psk: None, keepalive: None,
        };
        let limiter = Arc::new(RateLimiter::new(&Host::x25519_public(&keys[side]).into(), limit));
        Endpoint { side, tunnel: Tunnel::new(up, &setup, &limiter), limiter, trace: trace.clone(), f1: None }
    };
    (end(0, 1000), end(1, limit))
}

impl Endpoint {
    fn record(&self, source: Source, (answer, wire): Reply) -> Arrival {
        let label = match &answer {
            Answer::Failed(e) => e.clone(),
            Answer::Text(p) => format!("text {}", p.len()),
            Answer::Message(..) => scenarios::word_of(wire.as_ref().unwrap()).to_string(),
            Answer::Nothing if source == Source::Tunnel("handle_incoming_packet") => "done".into(),
            Answer::Nothing => "nothing".into(),
            Answer::Unsent(_) => "unsent".into(),
        };
        let f1 = match &self.tunnel {
            Tunnel::Port(t, _) => self.f1.is_some_and(|slot| t.current % 8 != slot && t.sessions[slot].is_some()),
            _ => false,
        };
        self.trace.borrow_mut().push(Observation {
            side: self.side, source, answer, queries: self.tunnel.ask(), f1,
        });
        (label, wire)
    }

    fn call(&mut self, c: Call) -> Arrival {
        let reply = self.tunnel.call(&c, &mut self.limiter);
        self.record(c.entry(), reply)
    }

    fn decapsulate(&mut self, b: &[u8]) -> Answer {
        let k = UpPacket::copy_from(b).try_into_wg().unwrap();
        let answer = match &mut self.tunnel {
            Tunnel::Up(t, _) => {
                let UpKind::Data(p) = k else { unreachable!() };
                t.decapsulate_with_session(p).map(|p| p.to_vec()).map_err(up_err)
            }
            Tunnel::Port(t, _) => {
                let pp::WgKind::Data(p) = port_kind(&k) else { unreachable!() };
                t.decapsulate_with_session::<Host>(p).map(|p| p.buf).map_err(port_err)
            }
        }.map_or_else(Answer::Failed, Answer::Text);
        self.record(Source::Tunnel("decapsulate_with_session"), (answer.clone(), None));
        answer
    }
}

impl End for Endpoint {
    fn receive(&mut self, b: &[u8], limited: bool) -> Arrival {
        let before = match &self.tunnel {
            Tunnel::Port(t, _) => Some((t.current % 8, t.session_counter)),
            _ => None,
        };
        let (source, reply) = self.tunnel.receive(b, limited, &self.limiter).expect("decoded scenario message");
        if let (Some((current, counter)), Tunnel::Port(t, _)) = (before, &self.tunnel) {
            if t.session_counter != counter && counter % 8 == current {
                self.f1 = Some((counter + 1) % 8);
            }
        }
        self.record(source, reply)
    }
    fn outgoing(&mut self, n: usize) -> Option<Vec<u8>> { self.call(Call::Out(vec![7; n], 1420)).1 }
    fn initiate(&mut self, force: bool) -> Option<Vec<u8>> { self.call(Call::Initiate(force)).1 }
    fn timers(&mut self) -> Arrival { self.call(Call::Timers) }
    fn queued(&mut self, mtu: u16) -> Option<Vec<u8>> { self.call(Call::Queued(mtu)).1 }
    fn expired(&self) -> bool { self.tunnel.ask().expired }
    fn in_use(&self, k: u32) -> bool { self.tunnel.in_use(k) }
    fn reset(&mut self) { self.call(Call::Reset); }
    fn key(&mut self, key: [u8; 32]) { self.call(Call::Key(key)); }
    fn psk(&mut self, key: [u8; 32]) { self.call(Call::Psk(Some(key))); }
}

// The mock clock is thread-local. Each run starts with a fresh one.
fn recovery(up: bool) -> Vec<(String, Vec<Observation>)> {
    std::thread::spawn(move || {
        let trace = Trace::default();
        let mut groups = vec![];
        scenarios::exercise(|limit| pair(up, limit, &trace), |name| {
            groups.push((name.to_owned(), trace.take()));
        });
        // Direct entry, without handle_incoming_packet. A 17-octet payload is
        // delivered and counted with 15 octets of padding.
        let (mut a, mut b) = pair(up, 1000, &trace);
        let i = a.initiate(true).unwrap();
        let r = b.receive(&i, false).1.unwrap();
        let k = a.receive(&r, false).1.unwrap();
        assert_eq!(b.decapsulate(&k), Answer::Text(vec![]));
        let rx = b.tunnel.ask().rx;
        let data = a.outgoing(17).unwrap();
        let mut padded = vec![7; 17];
        padded.resize(32, 0);
        assert_eq!(b.decapsulate(&data), Answer::Text(padded));
        assert_eq!(b.tunnel.ask().rx, rx + 32);
        assert_eq!(b.decapsulate(&data), Answer::Failed("DuplicateCounter".into()));
        let limit = u64::MAX - (1 << 13);
        for counter in [limit - 1, limit, u64::MAX] {
            let mut probe = data.clone();
            probe[8..16].copy_from_slice(&counter.to_le_bytes());
            let reason = if counter < limit { "InvalidAeadTag" } else { "ConnectionExpired" };
            assert_eq!(b.decapsulate(&probe), Answer::Failed(reason.into()));
        }
        b.reset();
        assert_eq!(b.decapsulate(&data), Answer::Failed("NoCurrentSession".into()));
        groups.push(("direct decapsulation".into(), trace.take()));
        groups
    }).join().unwrap()
}

// Both parsers see byte-for-byte identical initiations, from each implementation.
fn anonymous() {
    let key = [0x22; 32];
    let secret = x::StaticSecret::from(key);
    let public = x::PublicKey::from(&secret);
    for up in [true, false] {
        let mut bytes = pair(up, 1000, &Trace::default()).0.initiate(true).unwrap();
        for valid in [true, false] {
            if !valid { bytes[40] ^= 1; }
            let k = UpPacket::copy_from(&bytes[..]).try_into_wg().unwrap();
            let pp::WgKind::HandshakeInit(p) = port_kind(&k) else { unreachable!() };
            let UpKind::HandshakeInit(q) = k else { unreachable!() };
            let reference = gotatun_noise::handshake::parse_handshake_anon(&secret, &public, &q)
                .map(|h| (h.peer_index, h.peer_static_public)).map_err(up_err);
            let got = port::handshake::parse_handshake_anon::<Host>(
                &port::x25519::StaticSecret(key), &port::x25519::PublicKey(*public.as_bytes()), &p)
                .map(|h| (h.peer_index, h.peer_static_public)).map_err(port_err);
            assert_eq!(got, reference);
            if valid {
                assert_eq!(got.unwrap(), (p.sender_idx, Host::x25519_public(&[0x11; 32])));
            } else {
                assert_eq!(got.unwrap_err(), "InvalidAeadTag");
            }
        }
    }
    println!("parse_handshake_anon: 2 successes, 2 refusals");
}

// Drive the executable theorem itself with two tunnels on one device. The
// reference uses clones of a single upstream table with the same seed.
fn shared_table() {
    use port::index_table::IndexTable;
    let seed = || StdRng::seed_from_u64(955);
    let secret = [37; 32];
    let limiter = Arc::new(RateLimiter::new(&Host::x25519_public(&secret).into(), 1000));
    let table = UpTable::from_rng(seed());
    let mut reference = Vec::new();
    let mut setups = Vec::new();
    for i in 0..2 {
        let peer = Host::x25519_public(&[i + 1; 32]);
        let jitter = || StdRng::seed_from_u64(i as u64);
        reference.push(UpTunn::new_with_rng(secret.into(), peer.into(), None, None,
            table.clone(), limiter.clone(), jitter()));
        setups.push(port::run::Setup {
            secret: port::x25519::StaticSecret(secret), peer: port::x25519::PublicKey(peer),
            psk: None, keepalive: None, jitter: Dice(jitter()),
        });
    }
    let mut ops = vec![];
    let mut expected = vec![];
    let mut ids = vec![];
    for j in [0, 1, 0, 1] {
        let p = reference[j].format_handshake_initiation(true).unwrap();
        let id = p.sender_idx.get();
        assert!(!ids.contains(&id));
        ids.push(id);
        expected.push(up_sent(Some(p.into())).0);
        ops.push((j, Op::Initiate { force: true }));
    }
    assert!(ids.iter().all(|&id| table.in_use(id)));
    let (mut tunnels, replies, _, _, _, _) = port::exec_bridge::theorem_exec_wg(&mut Host, Dice(seed()), setups, ops);
    assert_eq!((tunnels.len(), replies.len()), (2, expected.len()));
    for (got, want) in replies.into_iter().zip(expected) {
        let Got::Sent(k) = got else { panic!("missing initiation") };
        assert_eq!(port_sent(k).0, want);
    }
    for t in &tunnels {
        for &id in &ids {
            assert_eq!(t.handshake.index_table.in_use(id, erased(), erased()), table.in_use(id));
        }
    }
    let (mut a, mut b) = (seed(), Dice(seed()));
    assert_eq!(UpTable::next_id(&mut a), IndexTable::next_id(&mut b));
    let a = UpTable::from_rng(a);
    let b = IndexTable::from_rng(b, ghost()).0;
    let (x, y) = (a.new_index(), b.new_index(erased(), erased()));
    assert_eq!(x.value(), y.value());
    assert!(a.clone().in_use(x.value()) && b.clone().in_use(y.value(), erased(), erased()));
    println!("theorem_exec_wg: 2 tunnels, 1 shared table, 4 distinct live indices; live table queries agree");

    // T7. These observations are outside the fixed-owner run. A normal Rust
    // drop removes upstream's reservation but leaves the port's entry behind.
    let id = x.value();
    drop(x);
    drop(y);
    assert_eq!((a.in_use(id), b.in_use(id, erased(), erased())), (false, true));
    drop(reference.remove(0));
    drop(tunnels.remove(0));
    let survivor = &tunnels[0].handshake.index_table;
    for (i, &value) in ids.iter().enumerate() {
        // Forced initiations alternated 0, 1, 0, 1. Tunnel 1 still owns both of its IDs.
        let observed = (table.in_use(value), survivor.in_use(value, erased(), erased()));
        assert_eq!(observed, (i % 2 == 1, true), "after dropping tunnel 0, draw {i}");
    }
    println!("T7 external drop: upstream released 1 standalone and 2 tunnel indices, port retained all 3, both retained 2 survivor indices");
}

pub fn check() {
    let (a, b) = (UpParams::default(), port::timers::TimerParams::default());
    for (x, y) in [
        (a.keepalive_timeout, b.keepalive_timeout),
        (a.new_handshake_timeout, b.new_handshake_timeout),
        (a.rekey_timeout, b.rekey_timeout),
        (a.rekey_after_time, b.rekey_after_time),
    ] {
        assert_eq!((x.start().as_nanos(), x.end().as_nanos()), (y.start, y.end));
    }
    assert_eq!(UpPsk::new([7; 32]).as_bytes(), port::psk::PresharedKey::new([7; 32]).as_bytes());
    println!("TimerParams::default and PresharedKey::new/as_bytes agree");
    let (reference, got) = (recovery(true), recovery(false));
    assert_eq!((reference.len(), got.len()), (14, 14));
    let mut excluded = 0;
    for ((name, expected), (other, actual)) in reference.into_iter().zip(got) {
        assert_eq!(name, other);
        assert_eq!(expected.len(), actual.len(), "{name}");
        let mut entries = BTreeMap::new();
        let mut host = 0;
        for (i, (mut a, mut b)) in expected.into_iter().zip(actual).enumerate() {
            // F1 keeps the new session out of the current slot. While it is
            // present but noncurrent, time_since_last_handshake and
            // has_active_session can differ. Compare every other field and reply.
            if b.f1 {
                excluded += 1;
                b.f1 = false;
                for q in [&mut a.queries, &mut b.queries] {
                    q.since = None;
                    q.active = false;
                }
            }
            assert_eq!(a, b, "{name}, step {i}");
            match a.source {
                Source::Tunnel(e) => *entries.entry(e).or_insert(0usize) += 1,
                Source::Host => host += 1,
            }
        }
        assert!(!entries.is_empty());
        println!("paired {name} {entries:?}, host only {host}");
    }
    assert_eq!(excluded, 38, "the paired F1 exclusions changed");
    println!("paired F1 exclusions: two query fields on {excluded} steps, no replies omitted");
    anonymous();
    shared_table();
}
