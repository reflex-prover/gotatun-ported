// The same schedules and assertions run against upstream alone and in both
// implementations in diff.rs. Each adapter delivers its own peer's output.
use mock_instant::thread_local::MockClock;
use std::time::Duration;

pub type Arrival = (String, Option<Vec<u8>>);
pub trait End {
    fn receive(&mut self, b: &[u8], limited: bool) -> Arrival;
    fn outgoing(&mut self, n: usize) -> Option<Vec<u8>>;
    fn initiate(&mut self, force: bool) -> Option<Vec<u8>>;
    fn timers(&mut self) -> Arrival;
    fn expired(&self) -> bool;
    fn queued(&mut self, mtu: u16) -> Option<Vec<u8>>;
    fn drain(&mut self, mtu: u16) -> Vec<Vec<u8>> { std::iter::from_fn(|| self.queued(mtu)).take(301).collect() }
    fn reset(&mut self);
    fn key(&mut self, key: [u8; 32]);
    fn psk(&mut self, key: [u8; 32]);
    fn in_use(&self, index: u32) -> bool;
}
pub fn word_of(b: &[u8]) -> &'static str { match (b[0], b.len()) { (1, _) => "initiation", (2, _) => "response", (3, _) => "cookie", (_, 32) => "keepalive", _ => "data" } }
fn u32_at(b: &[u8], i: usize) -> u32 { u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) }


fn arrive(e: &mut impl End, b: &[u8]) -> Arrival { e.receive(b, true) }
fn raw(e: &mut impl End, b: &[u8]) -> String { e.receive(b, false).0 }
fn answer(e: &mut impl End, b: &[u8]) -> Vec<u8> { let (w, r) = arrive(e, b); r.unwrap_or_else(|| panic!("{w}")) }
fn wait(ms: u64) { MockClock::advance(Duration::from_millis(ms)); }
/// A handshake from `a`, and its confirmation.
fn connect(a: &mut impl End, b: &mut impl End) {
    let i = a.initiate(true).unwrap();
    let r = answer(b, &i);
    let k = answer(a, &r);
    assert_eq!(arrive(b, &k).0, "text 0");
}

pub fn exercise<E: End>(pair_with: impl Fn(u64) -> (E, E), mut report: impl FnMut(&str)) {
    let pair = || pair_with(1000);
    // R1 an initiation that nobody answers is sent again, new, after 5 to 5.333 seconds; the answer to the one before still counts, once
    let (mut a, mut b) = pair();
    let first = a.outgoing(40).unwrap();
    assert_eq!(word_of(&first), "initiation");
    assert_eq!(a.outgoing(40), None);
    wait(4_999);
    assert_eq!(a.timers().0, "nothing");
    wait(335);
    let second = a.timers().1.unwrap();
    assert!(word_of(&second) == "initiation" && u32_at(&second, 4) != u32_at(&first, 4) && second[8..40] != first[8..40]);
    let r = answer(&mut b, &first);
    let k = answer(&mut a, &r);
    assert_eq!((word_of(&k), arrive(&mut b, &k).0.as_str()), ("keepalive", "text 0"));
    assert_eq!(arrive(&mut a, &r).0, "UnexpectedPacket");
    report("R1 an initiation is sent again: as documented");

    // R2 after 90 seconds without an answer the attempt ends and the waiting packets are dropped; the next packet starts over
    let (mut a, _) = pair();
    a.outgoing(40).unwrap();
    let mut sent = 1;
    let ended = (0..=91).find_map(|_| { wait(1_000); match a.timers().0.as_str() { "initiation" => sent += 1, "nothing" => {}, w => return Some(w.to_string()) } None }).expect("timer did not expire");
    assert!(ended == "ConnectionExpired" && a.expired() && (14..=18).contains(&sent), "{ended} {sent}");
    assert_eq!(a.timers().0, "ConnectionExpired");
    assert!(a.queued(1420).is_none());
    assert_eq!(word_of(&a.outgoing(40).unwrap()), "initiation");
    assert!(!a.expired());
    report("R2 the attempt ends after 90 seconds: as documented");

    // R3 packets wait for the handshake, 256 of them, and go out in their order
    let (mut a, mut b) = pair();
    let i = a.outgoing(16).unwrap();
    for n in 2..=300 { assert_eq!(a.outgoing(16 * n), None); }
    let r = answer(&mut b, &i);
    let k = answer(&mut a, &r);
    assert_eq!(arrive(&mut b, &k).0, "text 0");
    let out: Vec<Vec<u8>> = a.drain(8192);
    assert_eq!(out.len(), 256);
    for (n, p) in out.iter().enumerate() { assert_eq!(arrive(&mut b, p).0, format!("text {}", 16 * (n + 1))); }
    report("R3 packets wait: as documented");

    // R4 a session older than 180 seconds is gone at the next run of the timers: neither end sends or takes anything with it
    let (mut a, mut b) = pair();
    connect(&mut a, &mut b);
    let late = a.outgoing(32).unwrap();
    wait(180_001);
    assert_ne!(b.timers().0, "ConnectionExpired");
    assert_eq!(arrive(&mut b, &late).0, "NoCurrentSession");
    assert_eq!(a.timers().0, "initiation");
    assert_eq!(a.outgoing(32), None);
    report("R4 an old session is dropped: as documented");

    // R5 nine minutes without a new session: sessions, attempts and waiting packets are cleared
    let (mut a, mut b) = pair();
    connect(&mut a, &mut b);
    wait(540_000);
    assert_eq!((b.timers().0.as_str(), b.expired()), ("ConnectionExpired", true));
    report("R5 no new session for nine minutes: as documented");

    // R6 data that comes late, twice, or too late
    let (mut a, mut b) = pair();
    connect(&mut a, &mut b);
    let p: Vec<_> = (0..8300).map(|_| a.outgoing(32).unwrap()).collect();
    assert_eq!(["0", "2", "1"].map(|i| arrive(&mut b, &p[i.parse::<usize>().unwrap()]).0), ["text 32", "text 32", "text 32"]);
    assert_eq!(arrive(&mut b, &p[1]).0, "DuplicateCounter");
    assert_eq!(arrive(&mut b, &p[8299]).0, "text 32");
    assert_eq!([2, 50, 107, 108, 109, 8299].map(|i| arrive(&mut b, &p[i]).0), ["InvalidCounter", "InvalidCounter", "InvalidCounter", "text 32", "text 32", "DuplicateCounter"]);
    report("R6 late and repeated data: as documented");

    // R7 a message with one wrong bit is an error and changes nothing: the right one still counts
    let (mut a, mut b) = pair();
    let wrong = |p: &[u8], i: usize| { let mut p = p.to_vec(); p[i] ^= 4; p };
    let i = a.initiate(false).unwrap();
    for n in 1..132 { assert_eq!(arrive(&mut b, &wrong(&i, n)).0, "InvalidMac", "{n}"); }
    for n in [8, 40, 88] { assert_eq!(raw(&mut b, &wrong(&i, n)), "InvalidAeadTag", "{n}"); }
    let r = answer(&mut b, &i);
    for n in [8, 9, 12, 43, 44, 59, 60, 75] { assert_eq!(arrive(&mut a, &wrong(&r, n)).0, "InvalidMac"); }
    assert_eq!([8, 12, 44].map(|n| raw(&mut a, &wrong(&r, n))), ["UnexpectedPacket", "InvalidAeadTag", "InvalidAeadTag"]);
    let k = answer(&mut a, &r);
    let d = a.outgoing(32).unwrap();
    assert_eq!([4, 8, 16, 47, 48, 63].map(|n| arrive(&mut b, &wrong(&d, n)).0), ["NoCurrentSession", "InvalidAeadTag", "InvalidAeadTag", "InvalidAeadTag", "InvalidAeadTag", "InvalidAeadTag"]);
    assert_eq!([arrive(&mut b, &d).0, arrive(&mut b, &k).0], ["text 32", "text 0"]);
    report("R7 a wrong bit: as documented");

    // R8 an initiation that was seen before, or is not later than one that was
    let (mut a, mut b) = pair();
    let i = a.initiate(false).unwrap();
    wait(1_000);
    let j = a.initiate(true).unwrap();
    assert_eq!(arrive(&mut b, &j).0, "response");
    assert_eq!([arrive(&mut b, &j).0, arrive(&mut b, &i).0], ["WrongTai64nTimestamp", "WrongTai64nTimestamp"]);
    report("R8 an initiation again: as documented");

    // R9 a response that nobody waits for; a message of another peer; a message with another preshared key
    let (mut a, mut b) = pair();
    let i = a.initiate(false).unwrap();
    let r = answer(&mut b, &i);
    assert_eq!(arrive(&mut b, &r).0, "InvalidMac");
    assert_eq!(raw(&mut b, &r), "UnexpectedPacket");
    for _ in 0..2 { a.initiate(true).unwrap(); }
    assert_eq!(arrive(&mut a, &r).0, "UnexpectedPacket");
    b.key([0x33u8; 32]);
    let j = b.initiate(false).unwrap();
    assert_eq!(raw(&mut a, &j), "WrongKey");
    let (mut a, mut b) = pair();
    b.psk([1u8; 32]);
    let r = a.initiate(false).map(|i| answer(&mut b, &i)).unwrap();
    assert_eq!(arrive(&mut a, &r).0, "InvalidAeadTag");
    report("R9 a message for nobody here: as documented");

    // R10 a cookie: the message that it answers was not taken; the next one carries it, for 120 seconds
    let (mut a, mut b) = pair_with(1);
    let i = a.initiate(false).unwrap();
    assert_eq!(arrive(&mut b, &i).0, "response");
    wait(10);
    let j = a.initiate(true).unwrap();
    let c = answer(&mut b, &j);
    assert_eq!(word_of(&c), "cookie");
    assert_eq!([4, 8, 40, 63].map(|n| arrive(&mut a, &wrong(&c, n)).0), ["WrongIndex", "InvalidAeadTag", "InvalidAeadTag", "InvalidAeadTag"]);
    assert_eq!([arrive(&mut b, &c).0, arrive(&mut pair().0, &c).0], ["WrongIndex", "UnexpectedPacket"]);
    let k = a.initiate(true).unwrap();
    assert_eq!((arrive(&mut a, &c).0.as_str(), &k[132..]), ("WrongIndex", &[0u8; 16][..]));
    let c = answer(&mut b, &k);
    assert_eq!(arrive(&mut a, &c).0, "done");
    wait(10);
    let l = a.initiate(true).unwrap();
    assert_ne!(&l[132..], &[0u8; 16][..]);
    let r = answer(&mut b, &l);
    assert_eq!(word_of(&r), "response");
    assert_eq!(arrive(&mut a, &r).0, "keepalive");
    assert_ne!(a.timers().0, "ConnectionExpired");
    wait(120_000);
    assert_ne!(a.timers().0, "ConnectionExpired");
    assert_eq!(&a.initiate(true).unwrap()[132..], &[0u8; 16][..]);
    report("R10 a cookie: as documented");

    // R11 a new session in time: at 120 seconds after sending and at 165 after receiving, by the end that initiated; after 15 seconds
    // without a word back, by either; and an empty packet 10 seconds after data with nothing to send
    let (mut a, mut b) = pair();
    connect(&mut a, &mut b);
    wait(1_000);
    for e in [&mut a, &mut b] { assert_eq!(e.timers().0, "nothing"); }
    let d = a.outgoing(32).unwrap();
    assert_eq!(arrive(&mut b, &d).0, "text 32");
    wait(9_999);
    assert_eq!(b.timers().0, "nothing");
    wait(1);
    let k = b.timers().1.unwrap();
    assert_eq!((word_of(&k), arrive(&mut a, &k).0.as_str()), ("keepalive", "text 0"));
    let d = b.outgoing(32).unwrap();
    wait(15_334);
    assert_eq!(b.timers().0, "initiation");
    assert_eq!(arrive(&mut a, &d).0, "text 32");
    wait(120_000);
    assert_eq!(a.timers().0, "initiation");
    let (mut a, mut b) = pair();
    connect(&mut a, &mut b);
    wait(1_000);
    a.timers();
    let d = b.outgoing(32).unwrap();
    arrive(&mut a, &d);
    wait(10_000);
    assert_eq!(a.timers().0, "keepalive");
    wait(153_999);
    assert_eq!(a.timers().0, "nothing");
    wait(1);
    assert_eq!(a.timers().0, "initiation");
    report("R11 a new session in time: as documented");

    // R12 a reset and a new private key drop the sessions and free their indices; a new preshared key does not
    let (mut a, mut b) = pair();
    let i = a.initiate(false).unwrap();
    let r = answer(&mut b, &i);
    let (x, y) = (u32_at(&r, 8), u32_at(&r, 4));
    let k = answer(&mut a, &r);
    arrive(&mut b, &k);
    assert!(a.in_use(x) && b.in_use(y));
    b.psk([1u8; 32]);
    let d = a.outgoing(32).unwrap();
    assert_eq!(arrive(&mut b, &d).0, "text 32");
    a.reset();
    b.key([0x22u8; 32]);
    assert!(!a.in_use(x) && !b.in_use(y));
    assert_eq!(arrive(&mut b, &d).0, "NoCurrentSession");
    for e in [&mut a, &mut b] { assert_eq!(word_of(&e.outgoing(32).unwrap()), "initiation"); }
    report("R12 a reset, a new key: as documented");

    // R13 both ends initiate at once: both handshakes complete, and data goes both ways
    let (mut a, mut b) = pair();
    let (i, j) = (a.initiate(false).unwrap(), b.initiate(false).unwrap());
    let (r, q) = (answer(&mut b, &i), answer(&mut a, &j));
    let (k, l) = (answer(&mut a, &r), answer(&mut b, &q));
    assert_eq!([arrive(&mut b, &k).0, arrive(&mut a, &l).0], ["text 0", "text 0"]);
    for _ in 0..3 {
        let d = a.outgoing(32).unwrap();
        assert_eq!(arrive(&mut b, &d).0, "text 32");
        let d = b.outgoing(48).unwrap();
        assert_eq!(arrive(&mut a, &d).0, "text 48");
    }
    report("R13 two handshakes at once: as documented");
}
