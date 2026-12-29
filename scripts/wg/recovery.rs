// The recovery paths of gotatun-noise (docs/ghost-log/wg/recovery-paths.md), run on the unmodified upstream crate.
use gotatun_crypto::x25519::{PublicKey, StaticSecret};
use gotatun_noise::{index_table::IndexTable, rate_limiter::RateLimiter, PresharedKey, Tunn, TunnResult};
use gotatun_packet::{Packet, WgKind};
mod scenarios;
use scenarios::{word_of, Arrival};
use rand10::{rngs::StdRng, SeedableRng};
use std::sync::Arc;
use zerocopy::IntoBytes;

struct End { t: Tunn, table: IndexTable, limiter: Arc<RateLimiter> }

/// Two ends. `limit`: the handshake messages that `b` takes in a second before it asks for a cookie.
fn pair_with(limit: u64) -> (End, End) {
    let keys = [[0x11u8; 32], [0x22u8; 32]].map(StaticSecret::from);
    let publics = [PublicKey::from(&keys[0]), PublicKey::from(&keys[1])];
    let end = |i: usize, limit| {
        let (table, limiter) = (IndexTable::from_rng(StdRng::seed_from_u64(i as u64)), Arc::new(RateLimiter::new(&publics[i], limit)));
        End { t: Tunn::new(keys[i].clone(), publics[1 - i], None, None, table.clone(), limiter.clone()), table, limiter }
    };
    (end(0, 1000), end(1, limit))
}


fn wire(k: &WgKind) -> Vec<u8> {
    match k { WgKind::HandshakeInit(p) => p.as_bytes(), WgKind::HandshakeResp(p) => p.as_bytes(), WgKind::CookieReply(p) => p.as_bytes(), WgKind::Data(p) => p.as_bytes() }.to_vec()
}

impl scenarios::End for End {
    fn receive(&mut self, b: &[u8], limited: bool) -> Arrival {
        let p = Packet::copy_from(b);
        let r = if limited {
            match self.limiter.verify_packet((std::net::Ipv4Addr::LOCALHOST, 51820).into(), p) {
                Ok(k) => self.t.handle_incoming_packet(k),
                Err(r) => r,
            }
        } else {
            self.t.handle_incoming_packet(p.try_into_wg().unwrap())
        };
        match r {
            TunnResult::Done => ("done".into(), None),
            TunnResult::Err(e) => (format!("{e:?}"), None),
            TunnResult::WriteToNetwork(k) => (word_of(&wire(&k)).into(), Some(wire(&k))),
            TunnResult::WriteToTunnel(p) => (format!("text {}", p.len()), None),
        }
    }
    fn outgoing(&mut self, n: usize) -> Option<Vec<u8>> {
        self.t.handle_outgoing_packet(Packet::copy_from(&vec![7u8; n][..]), || 1420).map(|k| wire(&k))
    }
    fn initiate(&mut self, force: bool) -> Option<Vec<u8>> {
        self.t.format_handshake_initiation(force).map(|p| wire(&p.into()))
    }
    fn timers(&mut self) -> Arrival {
        match self.t.update_timers() {
            Ok(None) => ("nothing".into(), None),
            Ok(Some(k)) => (word_of(&wire(&k)).into(), Some(wire(&k))),
            Err(e) => (format!("{e:?}"), None),
        }
    }
    fn queued(&mut self, mtu: u16) -> Option<Vec<u8>> {
        self.t.get_queued_packets(|| mtu).next().map(|k| wire(&k))
    }
    fn drain(&mut self, mtu: u16) -> Vec<Vec<u8>> { self.t.get_queued_packets(|| mtu).map(|k| wire(&k)).collect() }
    fn expired(&self) -> bool { self.t.is_expired() }
    fn in_use(&self, k: u32) -> bool { self.table.in_use(k) }
    fn reset(&mut self) { self.t.reset() }
    fn key(&mut self, key: [u8; 32]) {
        self.t.set_static_private(StaticSecret::from(key), PublicKey::from(&StaticSecret::from(key)), self.limiter.clone())
    }
    fn psk(&mut self, key: [u8; 32]) { self.t.set_preshared_key(Some(PresharedKey::from(key))) }
}

// F1 is an upstream observation. The corrected port must avoid these sends.
fn responder_before_confirmation() {
    fn exchange(i: &mut Tunn, r: &mut Tunn, force: bool) -> (u32, WgKind) {
        let init = i.format_handshake_initiation(force).unwrap();
        let index = init.sender_idx.get();
        let TunnResult::WriteToNetwork(WgKind::HandshakeResp(resp)) =
            r.handle_incoming_packet(WgKind::HandshakeInit(init))
        else { panic!("expected a handshake response") };
        assert_eq!(resp.receiver_idx.get(), index);
        (index, WgKind::HandshakeResp(resp))
    }
    fn send(r: &mut Tunn) -> (u32, u64) {
        let packet = Packet::copy_from(&[7u8; 32][..]);
        let Some(WgKind::Data(data)) = r.handle_outgoing_packet(packet, || 1420)
        else { panic!("F1 expected transport data") };
        (data.header.receiver_idx.get(), data.header.counter.get())
    }

    let (mut i, mut r) = pair_with(100);
    let (fresh, _) = exchange(&mut i.t, &mut r.t, false);
    assert_eq!(send(&mut r.t), (fresh, 0));

    let (mut i, mut r) = pair_with(100);
    let (confirmed, response) = exchange(&mut i.t, &mut r.t, false);
    let TunnResult::WriteToNetwork(confirmation) = i.t.handle_incoming_packet(response)
    else { panic!("expected confirmation") };
    assert!(matches!(r.t.handle_incoming_packet(confirmation), TunnResult::WriteToTunnel(_)));
    assert_eq!(send(&mut r.t), (confirmed, 0));

    // Give each initiation a later timestamp. Deliver none of these responses.
    let mut current = confirmed;
    for n in 1..=9 {
        mock_instant::thread_local::MockClock::advance(std::time::Duration::from_millis(1));
        let (index, _) = exchange(&mut i.t, &mut r.t, true);
        if n == 8 {
            assert_ne!(index, confirmed);
            current = index;
        }
        assert_eq!(send(&mut r.t), (current, n % 8), "after {n} unconfirmed sessions");
    }
    println!("F1 responder sent before confirmation on the first session and switched on the eighth replacement");
}

fn main() {
    scenarios::exercise(pair_with, |group| println!("{group}"));
    responder_before_confirmation();
}
