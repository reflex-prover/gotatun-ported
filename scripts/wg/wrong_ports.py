"""Wrong ports from the reviews of the specification (docs/ghost-log/wg/spec-changes.md), as controls.py has them. All 39 of round 1, all 35 of
round 2, all 32 of round 3 and all 33 of round 4 are here; fifteen, fourteen, four and seven of them verified before the changes that
spec-changes.md names. Where the source has changed since, the edits are adapted to it. Those after each round are ours, for what the gaps were
closed with."""

# Check the frame right after the call, before unfolding the rest of its contract.
REFUSAL_FRAME = (
    'ports/wg/contracts.rs', "    Tunn::handle_incoming_packet(t, m, host)\n",
    "    hide(Tunn::ready);\n    hide(Tunn::ran);\n    hide(took);\n    hide(Tunn::moves_on);\n"
    "    let result = Tunn::handle_incoming_packet(t, m, host);\n"
    "    assert(result is Err ==> *t == (Tunn { journal: t.journal, ..*old(t) }));\n"
    "    proof { reveal(Tunn::ready); reveal(Tunn::ran); reveal(took); reveal(Tunn::moves_on); }\n    result\n")

# Avoid unrelated quantified facts in the response, reset and initiation proofs.
# The same hints verify on the unchanged harness.
RESPONSE_HINT = (
    'ports/wg/tunn.rs',
    '        hide(round_trip);\n        hide(Journal::numbered);',
    '        hide(round_trip);\n        hide(Journal::numbered);\n        hide(fed);')
RESET_START = ('        let ghost (t0, h0, s0) = (*self, *host, self.s());\n'
               '        proof { self.indices_held(s0.sessions); }\n        self.clear_all(host);')
RESET_HINT = ('ports/wg/tunn.rs', RESET_START, '        hide(Journal::numbered);\n' + RESET_START)
INIT_HIDE = '        hide(initiates);\n        hide(Journal::numbered);'
INIT_HINT = ('ports/wg/tunn.rs', INIT_HIDE, '        hide(in_turn);\n' + INIT_HIDE)

# Keep the collision loop's quantified book facts local to the page bound.
# These proof hints also verify without the mutations.
INDEX_HINTS = [
    ('ports/wg/index_table.rs',
     '        let (mut g, lock) = self.0.lock(Tracked(turn));\n        if g.used.len() as u64',
     '        hide(book_right);\n        let (mut g, lock) = self.0.lock(Tracked(turn));\n        if g.used.len() as u64'),
    ('ports/wg/index_table.rs',
     '                    let b = g.book@@;',
     '                    let b = g.book@@;\n                    assert(0 <= page.key() < self.id().pages) by { reveal(book_right); }'),
]

CASES = [('Review round 1, w01: a packet with counter 0 starts the replay window anew',
  [('ports/wg/session.rs',
    '        // After decryption is done, check counter again, and mark as received\n',
    '        // The first packet of a session: the window starts here\n'
    '        if counter == 0 {\n'
    '            self.receiving_key_counter = ReceivingKeyCounterValidator::default();\n'
    '        }\n'
    '        // After decryption is done, check counter again, and mark as received\n')],
  'whole'),
 ('Review round 1, w02: after a jump ahead the window resumes at the counter just taken, not after it',
  [('ports/wg/session.rs', '        self.set_bit(counter);\n        self.next = counter + 1;\n', '        self.set_bit(counter);\n        self.next = counter;\n')],
  'whole'),
 ('Review round 1, w03: a counter too far back is told as a duplicate (contracts of both helpers changed along)',
  [('ports/wg/session.rs',
    '            return Err(WireGuardError::InvalidCounter);\n        }\n        if self.check_bit(counter) {\n            Err(',
    '            return Err(WireGuardError::DuplicateCounter);\n        }\n        if self.check_bit(counter) {\n            Err('),
   ('ports/wg/session.rs',
    'Err(e) => if counter + window() < self.next { why(e) == Some(Why::TooOld) } else { got.contains(counter as nat) && why(e) == Some(Why::Repeated) },',
    'Err(e) => (counter + window() < self.next || got.contains(counter as nat)) && why(e) == Some(Why::Repeated),'),
   ('ports/wg/session.rs',
    'Err(e) => if counter + window() < x.next { why(e) == Some(Why::TooOld) } else { x.got.contains(counter as nat) && why(e) == Some(Why::Repeated) },',
    'Err(e) => (counter + window() < x.next || x.got.contains(counter as nat)) && why(e) == Some(Why::Repeated),')],
  'whole'),
 ("Review round 1, w04: the receiver's limit is off by one",
  [('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);',
    '        if counter > REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);')],
  'whole'),
 ("Review round 1, w05: the receiver's limit counts the packets taken, not the counter",
  [('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);',
    '        if self.receiving_key_counter.receive_cnt >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);')],
  'whole'),
 ('Review round 1, w06: the session goes into the ring with counter 0 although the confirming keepalive used it',
  [('ports/wg/tunn.rs',
    '            Err(_) => vstd::pervasive::unreached(),\n        };\n        // Store new session in next slot\n',
    '            Err(_) => vstd::pervasive::unreached(),\n'
    '        };\n'
    '        // The keepalive is not data: the session starts at 0\n'
    '        session.sending_key_counter = 0;\n'
    '        // Store new session in next slot\n')],
  'whole'),
 ('Review round 1, w07: a keepalive does not use up a counter',
  [('ports/wg/session.rs', '        self.sending_key_counter += 1;\n', '        if packet.len() > 0 {\n            self.sending_key_counter += 1;\n        }\n')],
  'whole'),
 ("Review round 1, w08: the sender's limit is off by one",
  [('ports/wg/session.rs', '        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {\n', '        if self.sending_key_counter > REJECT_AFTER_MESSAGES {\n')],
  'whole'),
 ('Review round 1, w09: at the limit the packet comes back empty (contracts of both functions changed along)',
  [('ports/wg/tunn.rs',
    '        let ghost (t0, h0, s0) = (*self, *host, self.s());\n        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {',
    '        hide(Journal::kept);\n        hide(in_turn);\n'
    '        let ghost (t0, h0, s0) = (*self, *host, self.s());\n        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {'),
   ('ports/wg/session.rs',
    '            return Err(packet);\n        }\n        let sending_key_counter',
    '            return Err(Packet::new());\n        }\n        let sending_key_counter'),
   ('ports/wg/session.rs',
    'old(self).sending_key_counter >= message_limit() ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),',
    'old(self).sending_key_counter >= message_limit() ==> r is Err && *self == *old(self),'),
   ('ports/wg/tunn.rs',
    '            !can_send(old(self).s()) ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),',
    '            !can_send(old(self).s()) ==> r is Err && *self == *old(self),')],
  'whole'),
 ('Review round 1, w10: a reset forgets the greatest timestamp (contract changed along)',
  [('ports/wg/handshake.rs',
    '            self.wf(), self.state is None, self.previous is None, self.same_party(*old(self)), self.cookies == old(self).cookies,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        replace(&mut self.previous, HandshakeState::None).free(Tracked(turn));\n'
    '        replace(&mut self.state, HandshakeState::None).free(Tracked(turn));\n',
    '            self.wf(), self.state is None, self.previous is None, self.same_party(*old(self)), self.cookies == old(self).cookies,\n'
    '            self.latest() == 0, self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        replace(&mut self.previous, HandshakeState::None).free(Tracked(turn));\n'
    '        replace(&mut self.state, HandshakeState::None).free(Tracked(turn));\n'
    '        self.last_handshake_timestamp = Tai64N::zero();\n'), RESET_HINT],
  'whole'),
 ('Review round 1, w11: the greatest timestamp is kept only when its second is a new one',
  [('ports/wg/handshake.rs',
    '        self.last_handshake_timestamp = timestamp;\n',
    '        if timestamp.secs > self.last_handshake_timestamp.secs {\n            self.last_handshake_timestamp = timestamp;\n        }\n')],
  'whole'),
 ('Review round 1, w12: timestamps sent are cut to whole seconds',
  [('ports/wg/handshake.rs', '        push_be_u32(&mut octets, (stamp % 1_000_000_000) as u32);\n', '        push_be_u32(&mut octets, 0);\n')],
  'whole'),
 ("Review round 1, w13: a new private key sets the stamper's start to 1970 (contract changed along)",
  [('ports/wg/handshake.rs',
    '            self.index_table == old(self).index_table, self.stamper == old(self).stamper, self.cookies == old(self).cookies,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.params.preshared_key == old(self).params.preshared_key,\n'
    '            self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        self.params.set_static_private::<H>(private_key, public_key);\n',
    '            self.index_table == old(self).index_table, self.cookies == old(self).cookies,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.params.preshared_key == old(self).params.preshared_key,\n'
    '            self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        self.stamper.duration_at_start = 0;\n'
    '        self.params.set_static_private::<H>(private_key, public_key);\n')],
  'whole'),
 ('Review round 1, w14: the time of day is never read: the stamper starts at 1970',
  [('ports/wg/handshake.rs', '            duration_at_start: host.system_time(),\n', '            duration_at_start: 0,\n')],
  'whole'),
 ('Review round 1, w15: the stamper takes the steady clock for the time of day',
  [('ports/wg/handshake.rs', '            duration_at_start: host.system_time(),\n', '            duration_at_start: host.now(),\n')],
  'whole'),
 ('Review round 1, w16: the label is 2^62 + 37 + t (TAI-UTC of today) and not 2^62 + 10 + t',
  [('ports/wg/handshake.rs', 'const TAI64_BASE: u64 = 0x4000_0000_0000_000a;', 'const TAI64_BASE: u64 = 0x4000_0000_0000_0025;')],
  'whole'),
 ('Review round 1, w17: the responder takes the new session into use when it answers',
  [('ports/wg/tunn.rs',
    '        self.timer_tick_session_established(false, slot); // New session established, we are not the initiator\n',
    '        self.timer_tick_session_established(false, slot); // New session established, we are not the initiator\n        self.set_current_session(slot);\n')],
  'whole'),
 ('Review round 1, w18: with no session in use, the last one made is used',
  [('ports/wg/tunn.rs',
    '        let ghost (t0, s0) = (*self, self.s());\n        let current = self.current;\n        let ghost slot = current as int % 8;\n',
    '        hide(run);\n'
    '        hide(legal);\n'
    '        hide(outs);\n'
    '        hide(inv);\n'
    '        hide(Journal::kept);\n'
    '        hide(Journal::numbered);\n'
    '        let ghost (t0, s0) = (*self, self.s());\n'
    '        // No session in use yet: take the last one made\n'
    '        let current = if self.sessions[self.current % N_SESSIONS].is_none() { self.session_counter.wrapping_sub(1) } else { self.current };\n'
    '        let ghost slot = current as int % 8;\n')],
  'whole'),
 ('Review round 1, w19: the responder hands a first packet straight to the socket, through a new host function with a default body',
  [('ports/wg/host.rs',
    '    /// Blake2s of both, one after the other.\n',
    '    /// Hands a data message to the socket at once.\n'
    '    fn send_now(&mut self, receiver: u32, counter: u64, packet: Vec<u8>)\n'
    '        ensures self.clock() == old(self).clock(), self.drawn() == old(self).drawn(), self.dates() == old(self).dates(), self.looks() == old(self).looks(),\n'
    '    {\n'
    '    }\n'
    '\n'
    '    /// Blake2s of both, one after the other.\n'),
   ('ports/wg/tunn.rs',
    '        ring::fresh(&mut session.receiving_index, &self.sessions);\n'
    '\n'
    '        // Store new session in next slot\n',
    '        ring::fresh(&mut session.receiving_index, &self.sessions);\n'
    '\n'
    '        // Save a round trip: the first packet goes with the response\n'
    '        let first = H::seal(&session.sender, super::bytes::counter_nonce(0), super::bytes::no_aad().as_slice(), super::bytes::no_aad().as_slice());\n'
    '        host.send_now(session.sending_index, 0, first);\n'
    '\n'
    '        // Store new session in next slot\n')],
  'gate'),
 ('Review round 1, w20: only the low 24 bits of our index go into the response',
  [('ports/wg/handshake.rs',
    '        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);\n'
    '        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n'
    '        self.differs(&mut local_index);\n'
    '        let local_index_val = local_index.value();\n'
    '        // msg.message_type = 2\n',
    '        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);\n'
    '        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n'
    '        self.differs(&mut local_index);\n'
    '        let local_index_val = local_index.value() % 0x0100_0000;\n'
    '        // msg.message_type = 2\n')],
  'whole'),
 ('Review round 1, w21: an index is the number of indices in use, not a random one (contracts changed along)',
  [('ports/wg/index_table.rs',
    '        // Find a free index by guessing. See the rationale here:\n',
    '        // The next number is free most of the time\n'
    '        let ghost before = g.used@;\n'
    '        let idx = g.used.len() as u32;\n'
    '        if g.used.insert(idx) {\n'
    '            let tracked token = g.tokens.borrow_mut().insert(idx);\n'
    '            lock.unlock(g, Tracked(turn));\n'
    '            proof { Turn::two(*turn, *old(turn)); }\n'
    '            return Index {\n'
    '                value: idx,\n'
    '                table: Self(Arc::clone(&self.0)),\n'
    '                token: Tracked(token),\n'
    '            };\n'
    '        }\n'
    '        assert(g.used@ =~= before);\n'
    '        // Find a free index by guessing. See the rationale here:\n'),
   ('ports/wg/index_table.rs',
    '        ensures r.wf(), r.table.id() == self.id(), *turn == *old(turn), drew(*old(page), *page, r.value),',
    '        ensures r.wf(), r.table.id() == self.id(), *turn == *old(turn),'),
   ('ports/wg/handshake.rs', 'host.drawn().last()) && drew(*old(page), *page, resp.sender_idx),\n', 'host.drawn().last()),\n'),
   ('ports/wg/handshake.rs', 'host.dates() == old(host).dates(), drew(*old(page), *page, r.0.sender_idx),\n', 'host.dates() == old(host).dates(),\n'),
   ('ports/wg/handshake.rs', 'old(host).dates() == host.dates(), drew(*old(page), *page, r.0.sender_idx),\n', 'old(host).dates() == host.dates(),\n')],
  'whole'),
 ('Review round 1, w22: the index of a response is given back to the table at once, while the session uses it',
  [('ports/wg/index_table.rs',
    '    /// Check if an index is already in the table. It is, if somebody has it.\n',
    '    /// Give an index back.\n'
    '    pub fn release(&self, value: u32, Tracked(turn): Tracked<&mut Turn>)\n'
    '        requires !old(turn).holds(),\n'
    '        ensures *turn == *old(turn),\n'
    '    {\n'
    '        let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '        g.used.remove(&value);\n'
    '        lock.unlock(g, Tracked(turn));\n'
    '        proof { Turn::two(*turn, *old(turn)); }\n'
    '    }\n'
    '\n'
    '    /// Check if an index is already in the table. It is, if somebody has it.\n'),
   ('ports/wg/tunn.rs',
    '        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeResp::LEN);\n',
    '        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeResp::LEN);\n'
    '        // The handshake is over\n'
    '        self.handshake.index_table.release(packet.sender_idx, Tracked(self.turn.borrow_mut()));\n')],
  'whole'),
 ('Review round 1, w23: an index is looked up under one lock and entered under another',
  [('ports/wg/index_table.rs',
    '            if g.used.insert(idx) {\n'
    '                let tracked token = g.tokens.borrow_mut().insert(idx);\n',
    '            if !g.used.contains(&idx) {\n'
    '                // Do not hold the lock longer than needed\n'),
   ('ports/wg/index_table.rs',
    '                    number_taken(self.id(), numbers, b, before, page.key(), idx);\n'
    '                }\n'
    '                lock.unlock(g, Tracked(turn));\n',
    '                    number_taken(self.id(), numbers, b, before, page.key(), idx);\n'
    '                }\n'
    '                lock.unlock(g, Tracked(turn));\n'
    '                let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '                g.used.insert(idx);\n'
    '                let tracked token = g.tokens.borrow_mut().insert(idx);\n'
    '                lock.unlock(g, Tracked(turn));\n'), *INDEX_HINTS],
  'whole'),
 ('Review round 1, w24: each packet received makes its session young again',
  [('ports/wg/tunn.rs',
    '        hide(Journal::numbered);\n        let ghost (t0, s0, m) =',
    '        hide(Journal::numbered);\n        hide(Journal::kept);\n        let ghost (t0, s0, m) ='),
   ('ports/wg/tunn.rs',
    '        self.set_current_session(slot);\n\n        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes',
    '        self.set_current_session(slot);\n'
    '        // It is in use\n'
    '        self.timers.session_timers[slot] = self.timers.get(TimeCurrent);\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.rx_bytes')],
  'whole'),
 ('Review round 1, w25: a keepalive is taken and told as nothing',
  [('ports/wg/tunn.rs',
    '        Ok(TunnResult::WriteToTunnel(decapsulated_packet))',
    '        if decapsulated_packet.is_empty() {\n            return Ok(TunnResult::Done);\n        }\n        Ok(TunnResult::WriteToTunnel(decapsulated_packet))')],
  'whole'),
 ('Review round 1, w26: a new private key also empties the queue',
  [('ports/wg/tunn.rs',
    '            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));\n        self.drop_sessions();\n',
    '            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));\n'
    '        self.drop_sessions();\n'
    '        self.packet_queue.clear();\n')],
  'whole'),
 ('Review round 1, w27: decapsulate_with_session, called by itself, tells every refusal as a forgery (contract changed along)',
  [('ports/wg/tunn.rs',
    '        let decapsulated_packet = self.decapsulate_with_session::<H>(packet)?;\n\n        let ghost t1',
    '        let decapsulated_packet = self.open_data::<H>(packet)?;\n\n        let ghost t1'),
   ('ports/wg/tunn.rs',
    '    /// Decrypt a WireGuard data packet using the current session.\n',
    '    /// Decrypt a WireGuard data packet using the current session.\n'
    '    #[verifier::spinoff_prover]\n'
    '    pub fn decapsulate_with_session<H: Host>(&mut self, packet: WgData) -> (r: Result<Packet, WireGuardError>)\n'
    '        requires old(self).ok(),\n'
    '        ensures match judge_data(old(self).s(), packet@) {\n'
    '            Ok(p) => r matches Ok(q) && q@ == p && self.ok() && self.settings() == old(self).settings() && self.journal.did(old(self).journal, seq![Event::Deliver { m: packet@ }]) && self.s().seen == '
    'old(self).s().seen\n'
    '                && self.handshake.index_table.id() == old(self).handshake.index_table.id(),\n'
    '            Err(y) => r is Err && *self == *old(self),\n'
    '        },\n'
    '    {\n'
    '        match self.open_data::<H>(packet) {\n'
    '            Ok(p) => Ok(p),\n'
    '            Err(_) => Err(WireGuardError::InvalidAeadTag),\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// Decrypt a WireGuard data packet using the current session.\n'),
   ('ports/wg/tunn.rs',
    '    pub fn decapsulate_with_session<H: Host>(\n        &mut self,\n        packet: WgData,\n    ) -> (r: Result<Packet, WireGuardError>)\n',
    '    fn open_data<H: Host>(\n        &mut self,\n        packet: WgData,\n    ) -> (r: Result<Packet, WireGuardError>)\n')],
  'whole'),
 ('Review round 1, w28: an initiation whose static key does not open is told as one of a wrong key (contract changed along)',
  [('ports/wg/handshake.rs',
    '        None => r == Err::<HalfHandshake, WireGuardError>(WireGuardError::InvalidAeadTag),\n    },\n{\n    proof { constants(); one_octet(); }\n    let peer_index',
    '        None => r is Err,\n    },\n{\n    proof { constants(); one_octet(); }\n    let peer_index'),
   ('ports/wg/handshake.rs',
    '    aead_chacha20_open::<H, 32>(\n        &mut peer_static_public,\n        &key,\n        0,\n        &packet.encrypted_static,\n        &hash,\n    )?;\n',
    '    if aead_chacha20_open::<H, 32>(\n'
    '        &mut peer_static_public,\n'
    '        &key,\n'
    '        0,\n'
    '        &packet.encrypted_static,\n'
    '        &hash,\n'
    '    ).is_err() {\n'
    '        return Err(WireGuardError::WrongKey);\n'
    '    }\n')],
  'whole'),
 ('Review round 1, w29: has_active_session goes by the time of the last timer run and not by the clock (contract changed along)',
  [('ports/wg/timers.rs',
    '            r == (self.s().current matches Some(i) && elapsed(host.clock(), self.s().zero, self.s().clock) - self.s().sessions[i].since < '
    'self.timers.rekey_after_time),\n',
    '            r == (self.s().current matches Some(i) && self.s().clock - self.s().sessions[i].since < self.timers.rekey_after_time),\n'),
   ('ports/wg/timers.rs',
    '        let session_age = self\n            .timers\n            .now(host)\n            .saturating_sub(',
    '        let session_age = self\n            .timers\n            .get(TimeCurrent)\n            .saturating_sub(')],
  'whole'),
 ('Review round 1, w30: preshared_key() always says that there is none (contract changed along)',
  [('ports/wg/tunn.rs',
    '        ensures self.settings().shared == match k { Some(k) => Some(*k), None => None }, self.s().id.psk == match k { Some(k) => k@, None => zeros(32) },\n    {\n        self.handshake.preshared_key()\n',
    '        ensures k matches Some(k) ==> self.settings().shared == Some(*k) && self.s().id.psk == k@,\n    {\n        // Do not hand out key material\n        None\n')],
  'whole'),
 ('Review round 1, w31: set_persistent_keepalive does not change an interval that is set (contract changed along)',
  [('ports/wg/timers.rs',
    '            self.timers.set_to(seconds), self.settings() ==',
    '            seconds is None ==> self.timers.persistent_keepalive is None, self.settings() =='),
   ('ports/wg/timers.rs',
    '        self.timers.persistent_keepalive = match seconds {\n            Some(s) => if s > 0 { Some(from_secs(s as u64)) } else { None },\n',
    '        self.timers.persistent_keepalive = match seconds {\n'
    '            Some(s) => if was_enabled { self.timers.persistent_keepalive } else if s > 0 { Some(from_secs(s as u64)) } else { None },\n')],
  'whole'),
 ('Review round 1, w32: a retry forgets the attempt just before it and keeps the oldest (contract changed along)',
  [('ports/wg/handshake.rs',
    '        replace(&mut self.previous, state).free(Tracked(turn));\n\n        self.init_mac1_and_mac2::<H>(&mut handshake, local_index_val);\n',
    '        if matches!(self.previous, HandshakeState::InitSent(_)) {\n'
    '            // Two are enough: the older one has waited longer\n'
    '            state.free(Tracked(turn));\n'
    '        } else {\n'
    '            replace(&mut self.previous, state).free(Tracked(turn));\n'
    '        }\n'
    '\n'
    '        self.init_mac1_and_mac2::<H>(&mut handshake, local_index_val);\n'),
   ('ports/wg/handshake.rs',
    '        &&& self.wf() && self.same_party(old) && self.previous == old.state && self.last_handshake_timestamp == old.last_handshake_timestamp\n',
    '        &&& self.wf() && self.same_party(old) && self.previous == (if old.previous is InitSent { old.previous } else { old.state }) && '
    'self.last_handshake_timestamp == old.last_handshake_timestamp\n'),
   ('ports/wg/tunn.rs',
    '        let ghost lost = match t1.handshake.previous.sent() { Some((i, _)) => Some(i), None => None };\n',
    '        let ghost lost = match t1.handshake.previous.sent() { Some(_) => t1.handshake.trying(), None => None };\n')],
  'whole'),
 ("Review round 1, w33: new_index asks in_use while it holds the table's lock",
  [('ports/wg/index_table.rs',
    '            if g.used.insert(idx) {\n',
    '            // Collisions are rare; count them\n'
    '            if self.in_use(idx, Tracked(None), Tracked(turn)) {\n'
    '                collisions = collisions.wrapping_add(1);\n'
    '            }\n'
    '            if g.used.insert(idx) {\n'),
   ('ports/wg/index_table.rs',
    '        // Find a free index by guessing. See the rationale here:\n',
    '        let mut collisions: usize = 0;\n        // Find a free index by guessing. See the rationale here:\n')],
  'whole'),
 ('Review round 1, w34: in_use returns early on a free index without giving the lock back',
  [('ports/wg/index_table.rs',
    '        let r = g.used.contains(&value);\n        proof { if let Some(x) = held { x.agree(g.tokens.borrow()); } }\n',
    '        proof { if let Some(x) = held { x.agree(g.tokens.borrow()); } }\n'
    '        if !g.used.contains(&value) {\n'
    '            return false;\n'
    '        }\n'
    '        let r = true;\n')],
  'whole'),
 ("Review round 1, w35: a replayed initiation is told as InvalidTai64nTimestamp (the error's view changed along)",
  [('ports/wg/errors.rs',
    '        WireGuardError::WrongTai64nTimestamp => Some(Why::Replayed),\n',
    '        WireGuardError::WrongTai64nTimestamp => Some(Why::Replayed),\n        WireGuardError::InvalidTai64nTimestamp => Some(Why::Replayed),\n'),
   ('ports/wg/handshake.rs', '            return Err(WireGuardError::WrongTai64nTimestamp);\n', '            return Err(WireGuardError::InvalidTai64nTimestamp);\n')],
  'whole'),
 ("Review round 1, w36: a repeated counter is told as LockFailed (the error's view changed along)",
  [('ports/wg/errors.rs',
    '        WireGuardError::DuplicateCounter => Some(Why::Repeated),\n',
    '        WireGuardError::DuplicateCounter => Some(Why::Repeated),\n        WireGuardError::LockFailed => Some(Why::Repeated),\n'),
   ('ports/wg/session.rs',
    '            Err(WireGuardError::DuplicateCounter)\n        } else {\n            Ok(())\n        }\n    }\n\n    /// Marks',
    '            Err(WireGuardError::LockFailed)\n        } else {\n            Ok(())\n        }\n    }\n\n    /// Marks')],
  'whole'),
 ('Review round 1, w37: a response has a field for its type octet, set to 1, and the view leaves the field out',
  [('ports/wg/packet.rs',
    'pub struct WgHandshakeResp {\n    pub sender_idx: u32,\n',
    'pub struct WgHandshakeResp {\n    /// The first octet on the wire.\n    pub packet_type: u8,\n    pub sender_idx: u32,\n'),
   ('ports/wg/packet.rs', '        WgHandshakeResp { sender_idx, receiver_idx,', '        WgHandshakeResp { packet_type: 1, sender_idx, receiver_idx,')],
  'whole'),
 ('Review round 1, w38: data that does not open is told as IncorrectPacketLength (given and the contracts on the way changed along)',
  [('ports/wg/errors.rs',
    '/// What an error says of a message.\n',
    '/// The error tells the reason `y`; those that name no reason stand for a forgery.\n'
    'pub open spec fn told(e: WireGuardError, y: Why) -> bool { why(e) == Some(y) || why(e) is None && y is Forged }\n'
    '\n'
    '/// What an error says of a message.\n'),
   ('ports/wg/session.rs',
    '            None => return Err(WireGuardError::InvalidAeadTag),\n        };\n\n        let packet = Packet',
    '            None => return Err(WireGuardError::IncorrectPacketLength),\n        };\n\n        let packet = Packet'),
   ('ports/wg/session.rs',
    '                Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),\n',
    '                Err(y) => r matches Err(e) && super::errors::told(e, y) && *self == *old(self),\n'),
   ('ports/wg/tunn.rs',
    '            Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),\n',
    '            Err(y) => r matches Err(e) && super::errors::told(e, y) && *self == *old(self),\n'),
   ('ports/wg/tunn.rs',
    '            Some(y) => r matches Err(e) && why(e) == Some(y) && *self == old && only_looked(h0',
    '            Some(y) => r matches Err(e) && super::errors::told(e, y) && *self == old && only_looked(h0'),
   ('ports/wg/tunn.rs', 'Some(y) => seq![Msg::Refused(y)], None => seq![] }', 'Some(y) => seq![Msg::Refused(y)], None => seq![Msg::Refused(Why::Forged)] }')],
  'whole'),
 ("Review round 1, w39: answering the peer's initiation drops our own attempt under way and keeps the older one (contract changed along)",
  [('ports/wg/handshake.rs',
    '        replace(&mut self.previous, state).free(Tracked(turn));\n\n        Ok(self.format_handshake_response(host, Ghost(packet@), Tracked(turn), Tracked(page)))\n',
    '        let (resp, mut session) = self.format_handshake_response(host, Ghost(packet@), Tracked(turn), Tracked(page));\n'
    '        // The peer was first: ours is not needed any more\n'
    '        if let HandshakeState::InitSent(s) = &state { session.receiving_index.differs(&s.local_index); }\n'
    '        state.free(Tracked(turn));\n'
    '        Ok((resp, session))\n'),
   ('ports/wg/handshake.rs',
    '        &&& self.wf() && self.same_party(old) && self.state is None && self.previous == old.state && self.last_rtt == old.last_rtt\n'
    '        &&& judge_initiation',
    '        &&& self.wf() && self.same_party(old) && self.state is None && self.previous == old.previous && old.apart(resp.sender_idx) && self.last_rtt == old.last_rtt\n'
    '        &&& judge_initiation'),
   ('ports/wg/tunn.rs',
    '        let ghost gone = index_in(t0.sessions@, slot as int);\n'
    '        let ghost lost = match t0.handshake.previous.sent() { Some((i, _)) => Some(i), None => None };\n',
    '        let ghost gone = index_in(t0.sessions@, slot as int);\n        let ghost lost = t0.handshake.trying();\n')],
  'whole'),
 ('Added after review round 1: a source of random numbers with a function that has a body',
  [('ports/wg/host.rs',
    '    /// Uniform between both, which are included.\n',
    '    /// Mixes what the caller gives into the source.\n'
    '    fn stir(&mut self, with: &[u8])\n'
    '        ensures self.rolled() == old(self).rolled(),\n'
    '    {\n'
    '    }\n'
    '\n'
    '    /// Uniform between both, which are included.\n')],
  'gate'),
 ('Added after review round 1: the host is also something else, whose functions have bodies',
  [('ports/wg/host.rs', 'pub trait Host: Sized {', 'pub trait Aside: Sized { fn aside(&mut self, octets: Vec<u8>) { } }\n\npub trait Host: Sized + Aside {')],
  'gate'),
 ('Added after review round 1: the lock asks nothing of who takes it',
  [('ports/wg/lock.rs', '        requires !old(turn).holds(),\n        ensures turn.holds(), r.1', '        ensures turn.holds(), r.1')],
  'gate'),
 ('Added after review round 1: new_index asks in_use while it holds the lock, on a second word that it does not',
  [('ports/wg/index_table.rs',
    '            if g.used.insert(idx) {\n',
    '            let tracked mut other = Turn::begin();\n'
    '            let _ = self.in_use(idx, Tracked(None), Tracked(&mut other));\n'
    '            if g.used.insert(idx) {\n')],
  'gate'),
 ('Added after review round 1: two indices are made of one number (new_index draws once for both ends of a pair)',
  [('ports/wg/index_table.rs',
    'let more = page.value().push((numbers.len(), idx));',
    'let more = page.value().push(((numbers.len() - 1) as nat, idx));')],
  'whole'),
 ('Added after review round 1: in_use says of every index that it is free (contract changed along)',
  [('ports/wg/index_table.rs', '        ensures held is Some ==> r, *turn == *old(turn),', '        ensures *turn == *old(turn),'),
   ('ports/wg/index_table.rs', '        let r = g.used.contains(&value);\n', '        let r = false;\n')],
  'whole'),
 ('Added after review round 1: the tuning that the caller sets is not kept (contracts changed along)',
  [('ports/wg/timers.rs',
    'self.handshake == old(self).handshake,\n'
    '            self.settings() == (Settings { params, ..old(self).settings() }), self.stays(*old(self)),\n'
    '    {\n'
    '        self.timers.dangerously_set_params(params);',
    'self.handshake == old(self).handshake,\n'
    '            self.timers.persistent_keepalive == old(self).timers.persistent_keepalive, self.stays(*old(self)),\n'
    '    {')],
  'whole'),
 ('Added after review round 1: a key set by the caller also turns the keepalive off (contract changed along)',
  [('ports/wg/run.rs',
    '    let ghost (t0, h0) = (*t, *host);\n',
    '    hide(ring::in_turn);\n    hide(Journal::kept);\n    let ghost (t0, h0) = (*t, *host);\n'),
   ('ports/wg/tunn.rs',
    '            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));\n'
    '        self.drop_sessions();\n',
    '            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));\n'
    '        self.drop_sessions();\n'
    '        self.timers.persistent_keepalive = None;\n'),
   ('ports/wg/tunn.rs',
    '    pub open spec fn ran<H: Host>(&self, old: Tunn<R>, h0: H, h1: H) -> bool { self.went(old, h0, h1) && self.settings() == old.settings() }',
    '    pub open spec fn ran<H: Host>(&self, old: Tunn<R>, h0: H, h1: H) -> bool { self.went(old, h0, h1) && self.settings() == (Settings { every: self.settings().every, ..old.settings() }) }')],
  'whole'),
 ('Added after review round 1: the tuning that a tunnel begins with lets a session be used for 200 seconds (contract changed along)',
  [('ports/wg/timers.rs',
    '            rekey_after_time: RangeInclusive { start: 120_000_000_000, end: 120_000_000_000 },\n',
    '            rekey_after_time: RangeInclusive { start: 200_000_000_000, end: 200_000_000_000 },\n'),
   ('ports/wg/timers.rs',
    '            rekey_after_time: RangeInclusive { start: REKEY_AFTER_TIME, end: REKEY_AFTER_TIME },\n',
    '            rekey_after_time: RangeInclusive { start: 200_000_000_000, end: 200_000_000_000 },\n')],
  'whole'),
 ('Added after review round 1: a public function whose contract is said nowhere else',
  [('ports/wg/tunn.rs',
    '    /// Check if the tunnel handshake has expired.\n',
    '    /// Bytes sent and received.\n'
    '    pub fn traffic(&self) -> (r: usize)\n'
    '    {\n'
    '        self.tx_bytes.wrapping_add(self.rx_bytes)\n'
    '    }\n'
    '\n'
    '    /// Check if the tunnel handshake has expired.\n')],
  'gate'),
 ('Added after review round 1: each packet sent is also printed, through a function of vstd',
  [('ports/wg/tunn.rs',
    '        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeResp::LEN);\n',
    '        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeResp::LEN);\n        vstd::pervasive::print_u64(self.tx_bytes as u64);\n')],
  'gate')]

CASES += [('Review round 2, x01: the responder leaves a first packet, with nonce 0, in a new public field of the tunnel for the caller to send along with the response',
  [('ports/wg/tunn.rs',
    '    /// Ghost: what this tunnel did.\n    pub journal: Journal,\n',
    '    /// Messages that go out along with the answer: the caller sends them and empties this.\n'
    '    pub outbox: Vec<WgKind>,\n'
    '    /// Ghost: what this tunnel did.\n'
    '    pub journal: Journal,\n'),
   ('ports/wg/tunn.rs',
    '            jitter_rng,\n            journal: Journal::new(Tracked(page)),\n',
    '            outbox: Vec::new(),\n            jitter_rng,\n            journal: Journal::new(Tracked(page)),\n'),
   ('ports/wg/tunn.rs',
    '        ring::fresh(&mut session.receiving_index, &self.sessions);\n\n        // Store new session in next slot\n',
    '        ring::fresh(&mut session.receiving_index, &self.sessions);\n'
    '        // Save a round trip: a first packet goes along with the response\n'
    '        let first = H::seal(&session.sender, super::bytes::counter_nonce(0), super::bytes::no_aad().as_slice(), super::bytes::no_aad().as_slice());\n'
    '        self.outbox.push(WgKind::Data(WgData { header: WgDataHeader { receiver_idx: session.sending_index, counter: 0 }, '
    'encrypted_encapsulated_packet_and_tag: first }));\n'
    '\n'
    '        // Store new session in next slot\n')],
  'whole'),
 ('Review round 2, x02: a packet refused for its counter is opened all the same and left in a new public field `late`',
  [('ports/wg/tunn.rs',
    '    /// Ghost: what this tunnel did.\n'
    '    pub journal: Journal,\n',
    '    /// Packets that came too late for the window. Some applications can still use them.\n'
    '    pub late: Vec<Packet>,\n'
    '    /// Ghost: what this tunnel did.\n'
    '    pub journal: Journal,\n'),
   ('ports/wg/tunn.rs',
    '            jitter_rng,\n'
    '            journal: Journal::new(Tracked(page)),\n',
    '            late: Vec::new(),\n'
    '            jitter_rng,\n'
    '            journal: Journal::new(Tracked(page)),\n'),
   ('ports/wg/tunn.rs',
    '        let ghost (w, h0) = (packet@, *host);\n'
    '        let r = match packet {\n',
    '        hide(run);\n'
    '        hide(legal);\n'
    '        hide(outs);\n'
    '        let ghost (w, h0) = (packet@, *host);\n'
    '        let late = match &packet { WgKind::Data(p) => self.peek::<H>(p), _ => None };\n'
    '        let r = match packet {\n'),
   ('ports/wg/tunn.rs',
    '            Err(e) => {\n'
    '                self.journal.act(Ghost(Event::Refuse { m: w }));\n',
    '            Err(e) => {\n'
    '                if let Some(p) = late { self.late.push(p); }\n'
    '                self.journal.act(Ghost(Event::Refuse { m: w }));\n'),
   ('ports/wg/tunn.rs',
    '    /// What a handler does with a message that the model lets in, and with one it does not.\n',
    '    /// The text of a data message, if it opens under the session that it names.\n'
    '    fn peek<H: Host>(&self, p: &WgData) -> (r: Option<Packet>)\n'
    '    {\n'
    '        for i in 0..N_SESSIONS\n'
    '            invariant N_SESSIONS == 8,\n'
    '        {\n'
    '            if let Some(s) = &self.sessions[i] {\n'
    '                if s.receiving_index.value() == p.header.receiver_idx {\n'
    '                    return match H::open(&s.receiver, super::bytes::counter_nonce(p.header.counter), p.encrypted_encapsulated_packet_and_tag.as_slice(), super::bytes::no_aad().as_slice()) {\n'
    '                        Some(b) => Some(Packet { buf: b }),\n'
    '                        None => None,\n'
    '                    };\n'
    '                }\n'
    '            }\n'
    '        }\n'
    '        None\n'
    '    }\n'
    '\n'
    '    /// What a handler does with a message that the model lets in, and with one it does not.\n')],
  'whole'),
 ("Review round 2, x03: a packet that the caller sends raw turns the persistent keepalive off (contract of the public function changed along; the port's own "
  'calls use the function under it)',
  [('ports/wg/tunn.rs',
    '    pub fn encapsulate_with_session<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)\n',
    '    fn encapsulate<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)\n'),
   ('ports/wg/tunn.rs',
    '        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {\n            Ok(encapsulated_packet) => {\n',
    '        match self.encapsulate::<H>(packet, Ghost(from)) {\n            Ok(encapsulated_packet) => {\n'),
   ('ports/wg/tunn.rs',
    '    /// Process an incoming WireGuard packet from the network.\n',
    '    /// Encapsulate a packet as it is.\n'
    '    pub fn encapsulate_with_session<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)\n'
    '        requires old(self).taking(from), plain(old(self).s(), from) == packet@,\n'
    '        ensures\n'
    '            can_send(old(self).s()) ==> (r matches Ok(d) && self.ok() && self.journal.did(old(self).journal, seq![Event::Send { from }])\n'
    '                && outputs(old(self).s(), Event::Send { from }) == seq![Msg::Net(Wire::Data(d@))] && self.s().seen == old(self).s().seen\n'
    '                && self.handshake.index_table.id() == old(self).handshake.index_table.id()),\n'
    '            !can_send(old(self).s()) ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),\n'
    '    {\n'
    '        let r = self.encapsulate::<H>(packet, Ghost(from));\n'
    '        if r.is_ok() {\n'
    '            // The caller sends cover traffic of its own: that keeps the mapping alive\n'
    '            let ghost t1 = *self;\n'
    '            self.timers.persistent_keepalive = None;\n'
    '            self.timers.persistent_keepalive_due = false;\n'
    '            proof { self.ticked_ok(t1); }\n'
    '        }\n'
    '        r\n'
    '    }\n'
    '\n'
    '    /// Process an incoming WireGuard packet from the network.\n')],
  'whole'),
 ("Review round 2, x04: data that the caller opens itself puts the timers' tuning back to the usual one and turns the keepalive off (contract of the public "
  'function changed along)',
  [('ports/wg/tunn.rs', '    pub fn decapsulate_with_session<H: Host>(\n', '    fn decapsulate<H: Host>(\n'),
   ('ports/wg/tunn.rs',
    '        let decapsulated_packet = self.decapsulate_with_session::<H>(packet)?;\n',
    '        let decapsulated_packet = self.decapsulate::<H>(packet)?;\n'),
   ('ports/wg/tunn.rs',
    '    /// Return a new handshake if appropriate, or `None` otherwise.\n',
    '    /// Decrypt a data packet for a caller that does the rest itself.\n'
    '    pub fn decapsulate_with_session<H: Host>(&mut self, packet: WgData) -> (r: Result<Packet, WireGuardError>)\n'
    '        requires old(self).ok(),\n'
    '        ensures match judge_data(old(self).s(), packet@) {\n'
    '            Ok(p) => r matches Ok(q) && q@ == p && self.ok() && self.journal.did(old(self).journal, seq![Event::Deliver { m: packet@ }]) && self.s().seen '
    '== old(self).s().seen\n'
    '                && self.handshake.index_table.id() == old(self).handshake.index_table.id(),\n'
    '            Err(y) => r matches Err(e) && why(e) == Some(y) && *self == *old(self),\n'
    '        },\n'
    '    {\n'
    '        let p = self.decapsulate::<H>(packet)?;\n'
    '        let ghost t1 = *self;\n'
    '        // Whoever opens data itself runs timers of its own: the usual ones here\n'
    '        self.timers.dangerously_set_params(TimerParams::default());\n'
    '        self.timers.persistent_keepalive = None;\n'
    '        proof { self.ticked_ok(t1); }\n'
    '        Ok(p)\n'
    '    }\n'
    '\n'
    '    /// Return a new handshake if appropriate, or `None` otherwise.\n'),
   ('ports/wg/tunn.rs', '        let p = self.decapsulate::<H>(packet)?;', '        hide(in_turn);\n        let p = self.decapsulate::<H>(packet)?;')],
  'whole'),
 ('Review round 2, x05: a refused message counts as a sign of life from the peer: it stops the wait for a new handshake and puts the keepalive off (contract '
  'changed along)',
  [REFUSAL_FRAME,
   ('ports/wg/tunn.rs',
    '            Err(e) => {\n                self.journal.act(Ghost(Event::Refuse { m: w }));\n',
    '            Err(e) => {\n'
    '                // Something arrived, so the peer is there\n'
    '                self.timer_tick(TimeLastPacketReceived);\n'
    '                self.journal.act(Ghost(Event::Refuse { m: w }));\n'),
   ('ports/wg/tunn.rs',
    '            // what is refused changes nothing: no session, no timer, no counter of the statistics\n'
    '            r is Err ==> *self == (Tunn { journal: self.journal, ..*old(self) }),\n',
    '')],
  'whole'),
 ('Review round 2, x06: pad_to_x16, called by itself, pads past the MTU (contract changed along; handle_outgoing_packet has a function of its own)',
  [('ports/wg/tunn.rs',
    'pub(super) fn pad_to_x16(mut packet: Packet, tun_mtu: u16) -> (r: Packet)\n'
    '    requires packet@.len() <= 0xffff,\n'
    '    ensures r@ == pad(packet@, tun_mtu as nat), r@.len() <= 0xffff,\n'
    '{',
    'fn pad_within(mut packet: Packet, tun_mtu: u16) -> (r: Packet)\n'
    '    requires packet@.len() <= 0xffff,\n'
    '    ensures r@ == pad(packet@, tun_mtu as nat), r@.len() <= 0xffff,\n'
    '{'),
   ('ports/wg/tunn.rs', '        let packet = pad_to_x16(packet, tun_mtu);\n', '        let packet = pad_within(packet, tun_mtu);\n'),
   ('ports/wg/tunn.rs',
    '// ---- the coupling, action by action ----\n',
    '/// Pad `packet` with `0`s to a multiple of 16.\n'
    'pub(super) fn pad_to_x16(mut packet: Packet, tun_mtu: u16) -> (r: Packet)\n'
    '    requires packet@.len() <= 0xffff,\n'
    '    ensures\n'
    '        packet@.len() <= r@.len() < packet@.len() + 16, r@.len() % 16 == 0, forall|i: int| 0 <= i < packet@.len() ==> r@[i] == packet@[i],\n'
    '        forall|i: int| packet@.len() <= i < r@.len() ==> r@[i] == 0,\n'
    '{\n'
    '    let n = next_multiple_of_16(packet.len());\n'
    '    packet.buf.resize(n, 0);\n'
    '    packet\n'
    '}\n'
    '\n'
    '// ---- the coupling, action by action ----\n')],
  'whole'),
 ('Review round 2, x07: no preshared key is kept as a key of 32 zeros, and preshared_key() gives that key (contracts changed along)',
  [('ports/wg/handshake.rs',
    'impl NoiseParams {\n',
    '/// Without a preshared key the paper mixes in 32 zeros, so there always is one.\n'
    'fn or_zeros(k: Option<PresharedKey>) -> (r: Option<PresharedKey>)\n'
    '    ensures r matches Some(q) && q@ == match k { Some(k) => k@, None => zeros(32) },\n'
    '{\n'
    '    match k { Some(k) => Some(k), None => Some(PresharedKey::new(ZERO_PRESHARED_KEY)) }\n'
    '}\n'
    '\n'
    'impl NoiseParams {\n'),
   ('ports/wg/handshake.rs',
    '            sending_mac1_key: initial_sending_mac_key,\n            preshared_key,\n',
    '            sending_mac1_key: initial_sending_mac_key,\n            preshared_key: or_zeros(preshared_key),\n'),
   ('ports/wg/handshake.rs',
    '        ensures self.wf(), self.preshared_key == preshared_key, self.id() == (Identity { psk: self.id().psk, ..old(self).id() }),\n'
    '    {\n'
    '        self.preshared_key = preshared_key;\n',
    '        ensures self.wf(), self.id() == (Identity { psk: match preshared_key { Some(k) => k@, None => zeros(32) }, ..old(self).id() }),\n'
    '    {\n'
    '        self.preshared_key = or_zeros(preshared_key);\n'),
   ('ports/wg/handshake.rs',
    '            self.wf(), self.params.preshared_key == preshared_key, self.id() == (Identity { psk: self.id().psk, ..old(self).id() }),\n',
    '            self.wf(), self.id() == (Identity { psk: match preshared_key { Some(k) => k@, None => zeros(32) }, ..old(self).id() }),\n'),
   ('ports/wg/handshake.rs', '            p.wf(), p.preshared_key == preshared_key, p.id() == (Identity {\n', '            p.wf(), p.id() == (Identity {\n'),
   ('ports/wg/handshake.rs', '            h.params.preshared_key == preshared_key,\n    {\n', '    {\n'),
   ('ports/wg/tunn.rs',
    '            t.timers.set_to(persistent_keepalive), t.settings() == (Settings { every: t.timers.persistent_keepalive, params: TimerParams::usual(), '
    'shared: preshared_key }),\n',
    '            t.timers.set_to(persistent_keepalive), t.timers.params == TimerParams::usual(),\n'),
   ('ports/wg/tunn.rs',
    'self.went(*old(self), *host, *host), self.settings() == (Settings { shared: preshared_key, ..old(self).settings() }),\n',
    'self.went(*old(self), *host, *host), self.timers.same_settings(old(self).timers),\n')],
  'whole'),
 ("Review round 2, x08: dangerously_handle_outgoing_packet, called by itself, drops the packet when there is no session (contract changed along; the port's "
  'own calls use another function)',
  [('ports/wg/tunn.rs',
    '    pub(super) fn dangerously_handle_outgoing_packet<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>, host: &mut H) -> (r: Option<WgKind>)\n',
    '    pub(super) fn send_or_queue<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>, host: &mut H) -> (r: Option<WgKind>)\n'),
   ('ports/wg/tunn.rs',
    '        self.dangerously_handle_outgoing_packet(packet, Ghost(from), host)\n',
    '        self.send_or_queue(packet, Ghost(from), host)\n'),
   ('ports/wg/timers.rs', '            let r = self.dangerously_handle_outgoing_packet(\n', '            let r = self.send_or_queue(\n'),
   ('ports/wg/tunn.rs',
    '    /// Encapsulate a single packet into a [`WgData`].\n',
    '    /// Encapsulate a packet that the caller has padded.\n'
    '    pub fn dangerously_handle_outgoing_packet<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>, host: &mut H) -> (r: Option<WgKind>)\n'
    '        requires old(self).ready(*old(host)), packet@.len() <= 0xffff, plain(old(self).s(), from) == packet@, from is Caller,\n'
    '        ensures self.ready(*host),\n'
    '    {\n'
    '        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {\n'
    '            Ok(p) => Some(WgKind::Data(p)),\n'
    '            // No session: it cannot be sent\n'
    '            Err(_) => None,\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// Encapsulate a single packet into a [`WgData`].\n')],
  'gate'),
 ("Review round 2, x09: an index is the least of 65536 numbers of the generator, so that the host's table by index stays short",
  [('ports/wg/index_table.rs',
    '        // Find a free index by guessing. See the rationale here:\n',
    '        // The host finds a session by its index in an array. Small numbers keep it short: take the least of some\n'
    '        let ghost start = g.rng.rolled();\n'
    '        let mut least = Self::next_id(&mut g.rng);\n'
    '        let ghost mut place: nat = start.len();\n'
    '        for i in 0..65535u32\n'
    '            invariant\n'
    '                start.len() <= place < g.rng.rolled().len(), g.rng.rolled()[place as int] == least,\n'
    '        {\n'
    '            let ghost numbers = g.rng.rolled();\n'
    '            let idx = Self::next_id(&mut g.rng);\n'
    '            if idx < least {\n'
    '                least = idx;\n'
    '                proof { place = numbers.len(); }\n'
    '            }\n'
    '        }\n'
    '        let ghost used0 = g.used@;\n'
    '        if g.used.insert(least) {\n'
    '            let tracked token = g.tokens.borrow_mut().insert(least);\n'
    '            proof {\n'
    '                page.agree(g.book.borrow());\n'
    '                let more = page.value().push((place, least));\n'
    '                page.update(g.book.borrow_mut(), more);\n'
    '                assert(more.drop_last() =~= old(page).value());\n'
    '            }\n'
    '            lock.unlock(g, Tracked(turn));\n'
    '            proof { Turn::two(*turn, *old(turn)); }\n'
    '            return Index { value: least, table: Self(Arc::clone(&self.0)), token: Tracked(token) };\n'
    '        }\n'
    '        assert(g.used@ =~= used0);\n'
    '        // Find a free index by guessing. See the rationale here:\n')],
  'whole'),
 ('Review round 2, x10: is_keepalive() says no of every keepalive: it forgets the tag of 16 octets (contract changed along)',
  [('ports/wg/packet.rs',
    '        ensures b == (self@.packet.len() == 16),\n    {\n        self.encrypted_encapsulated_packet_and_tag.len() == 16\n',
    '        ensures b == (self@.packet.len() == 0),\n    {\n        self.encrypted_encapsulated_packet_and_tag.len() == 0\n')],
  'whole'),
 ('Review round 2, x11: WgHandshakeResp::LEN is 148, the length of an initiation',
  [('ports/wg/packet.rs', '    pub const LEN: usize = 92;\n', '    pub const LEN: usize = 148;\n')],
  'whole'),
 ('Review round 2, x12: `Default` is implemented for TimerParams with 50 seconds before an initiation is sent again, beside the function of the same name',
  [('ports/wg/timers.rs',
    'pub struct Timers {\n',
    'impl Default for TimerParams {\n'
    '    /// For `..Default::default()`\n'
    '    fn default() -> (p: TimerParams) {\n'
    '        let mut p = TimerParams::default();\n'
    '        p.rekey_timeout = RangeInclusive { start: 50_000_000_000, end: 50_333_000_000 };\n'
    '        p\n'
    '    }\n'
    '}\n'
    '\n'
    'pub struct Timers {\n')],
  'gate'),
 ('Review round 2, x32: the last initiation is kept in a new public field of the handshake, for the caller to send again',
  [('ports/wg/handshake.rs',
    '    pub last_rtt: Option<u32>,\n}\n',
    '    pub last_rtt: Option<u32>,\n    /// The last initiation, to be sent again if it was lost.\n    pub again: Option<WgHandshakeInit>,\n}\n'),
   ('ports/wg/handshake.rs', '            last_rtt: None,\n', '            last_rtt: None,\n            again: None,\n'),
   ('ports/wg/handshake.rs',
    '        (handshake, Ghost(reading))\n',
    '        self.again = Some(WgHandshakeInit {\n'
    '            sender_idx: handshake.sender_idx, unencrypted_ephemeral: handshake.unencrypted_ephemeral, encrypted_static: handshake.encrypted_static,\n'
    '            timestamp: handshake.timestamp, mac1: handshake.mac1, mac2: handshake.mac2,\n'
    '        });\n'
    '        (handshake, Ghost(reading))\n'), RESPONSE_HINT],
  'whole'),
 ('Review round 2, x33: a handshake that is asked for too early waits in the call until the last initiation is as old as the retry time',
  [('ports/wg/tunn.rs',
    '        let ghost (t0, h0, s0) = (*self, *host, self.s());\n'
    '        if self.handshake.is_in_progress() && !force_resend {\n',
    '        // "Once every Rekey-Timeout": not before the last one is that old\n'
    '        if force_resend {\n'
    '            if let Some(sent) = self.handshake.timer() {\n'
    '                let mut turns: u64 = u64::MAX;\n'
    '                while turns > 0 && sent.elapsed(host) < self.timers.rekey_timeout\n'
    '                    invariant *self == *old(self), old(host).clock() <= host.clock(), host.drawn() == old(host).drawn(), host.dates() == old(host).dates(),\n'
    '                    decreases turns,\n'
    '                {\n'
    '                    turns = turns - 1;\n'
    '                }\n'
    '            }\n'
    '        }\n'
    '        let ghost (t0, h0, s0) = (*self, *host, self.s());\n'
    '        if self.handshake.is_in_progress() && !force_resend {\n'), INIT_HINT],
  'whole'),
 ('Review round 2, x13: the counter of an empty packet is not recorded',
  [('ports/wg/session.rs',
    '        // After decryption is done, check counter again, and mark as received\n        self.receiving_counter_mark(counter, Ghost(x))?;\n',
    '        // A keepalive carries nothing that could be repeated\n'
    '        if packet.len() > 0 {\n'
    '            self.receiving_counter_mark(counter, Ghost(x))?;\n'
    '        }\n')],
  'whole'),
 ('Review round 2, x14: a session that is taken into use starts with an empty window',
  [('ports/wg/tunn.rs',
    '        self.set_current_session(slot);\n\n        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes',
    '        let was = self.current;\n'
    '        self.set_current_session(slot);\n'
    '        if self.current != was {\n'
    '            // Taken into use: its window starts here\n'
    '            if let Some(s) = &mut self.sessions[slot] { s.receiving_key_counter = session::ReceivingKeyCounterValidator::default(); }\n'
    '        }\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.rx_bytes')],
  'whole'),
 ("Review round 2, x15: the receiver's limit is compared with the end of the window and not with the counter",
  [('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n',
    '        if self.receiving_key_counter.next >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n')],
  'whole'),
 ('Review round 2, x16: a counter at the limit is told as one that is too old',
  [('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::InvalidCounter);\n')],
  'whole'),
 ('Review round 2, x17: a new preshared key starts the counters of the sessions again, though they keep their keys',
  [('ports/wg/tunn.rs',
    '        self.handshake.set_preshared_key(preshared_key);\n        let ghost e = Event::SetPsk',
    '        self.handshake.set_preshared_key(preshared_key);\n'
    '        // A new key: the counters start again\n'
    '        let ghost t1 = *self;\n'
    '        for i in 0..N_SESSIONS\n'
    '            invariant\n'
    '                N_SESSIONS == 8, *self == (Tunn { sessions: self.sessions, ..t1 }),\n'
    '                forall|j: int| i <= j < 8 ==> #[trigger] self.sessions@[j] == t1.sessions@[j],\n'
    '                forall|j: int| 0 <= j < i ==> (match (t1.sessions@[j], #[trigger] self.sessions@[j]) { (Some(a), Some(b)) => b == (Session { '
    'sending_key_counter: 0, ..a }), (None, None) => true, _ => false }),\n'
    '        {\n'
    '            assert(self.sessions@[i as int] == t1.sessions@[i as int]);\n'
    '            if let Some(s) = &mut self.sessions[i] { s.sending_key_counter = 0; }\n'
    '        }\n'
    '        assert(index_in(self.sessions@, self.current as int % 8) == index_in(t1.sessions@, self.current as int % 8));\n'
    '        let ghost e = Event::SetPsk')],
  'whole'),
 ('Review round 2, x18: when the session in use has reached the limit, the one before it is used',
  [('ports/wg/tunn.rs',
    '                Err(p) => {\n                    assert(self.sessions =~= t0.sessions);\n                    return Err(p);\n                }\n',
    '                Err(p) => {\n'
    '                    // The one before it may have room\n'
    '                    let other = current.wrapping_sub(1) % N_SESSIONS;\n'
    '                    return match &mut self.sessions[other] { Some(s) => s.format_packet_data::<H>(p), None => Err(p) };\n'
    '                }\n')],
  'whole'),
 ("Review round 2, x19: a session that has reached the sender's limit is dropped at once",
  [('ports/wg/tunn.rs',
    '                Err(p) => {\n                    assert(self.sessions =~= t0.sessions);\n                    return Err(p);\n                }\n',
    '                Err(p) => {\n'
    '                    // Spent: it is of no more use\n'
    '                    if let Some(s) = self.sessions[current % N_SESSIONS].take() { s.free(Tracked(self.turn.borrow_mut())); }\n'
    '                    return Err(p);\n'
    '                }\n')],
  'whole'),
 ('Review round 2, x20: the greatest timestamp is kept rounded down to 2^24 ns, as the Linux kernel rounds those that it sends',
  [('ports/wg/handshake.rs',
    '        self.last_handshake_timestamp = timestamp;\n',
    "        // The kernel's timestamps have no more digits than this\n"
    '        self.last_handshake_timestamp = Tai64N { secs: timestamp.secs, nano: timestamp.nano & 0xff00_0000 };\n')],
  'whole'),
 ('Review round 2, x21: giving up forgets the greatest timestamp (contract changed along)',
  [('ports/wg/handshake.rs',
    '            self.wf(), self.state is Expired, self.previous is Expired, self.same_party(*old(self)), self.cookies == old(self).cookies,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,\n'
    '    {\n',
    '            self.wf(), self.state is Expired, self.previous is Expired, self.same_party(*old(self)), self.cookies == old(self).cookies,\n'
    '            self.latest() == 0, self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        // All is over\n'
    '        self.last_handshake_timestamp = Tai64N::zero();\n')],
  'whole'),
 ('Review round 2, x22: the wall clock is read anew for each initiation (contract changed along)',
  [('ports/wg/handshake.rs',
    '        let timestamp = self.stamper.stamp(host);\n',
    '        // The clock may have been set since\n        self.stamper = TimeStamper::new(host);\n        let timestamp = self.stamper.stamp(host);\n'),
   ('ports/wg/handshake.rs',
    '        &&& self.wf() && self.same_party(old) && self.previous == old.state && self.last_handshake_timestamp == old.last_handshake_timestamp\n'
    '        &&& m@ == initiation(old.id(), m.sender_idx, secret, old.stamper.date(reading), old.cookies.cookie())\n',
    '        &&& self.wf() && self.params == old.params && self.index_table == old.index_table && self.previous == old.state && self.last_handshake_timestamp '
    '== old.last_handshake_timestamp\n'
    '        &&& m@ == initiation(old.id(), m.sender_idx, secret, self.stamper.date(reading), old.cookies.cookie())\n')],
  'whole'),
 ('Review round 2, x23: the nanoseconds are rounded down to 2^24, so that a timestamp tells less of our clock',
  [('ports/wg/handshake.rs',
    '        push_be_u32(&mut octets, (stamp % 1_000_000_000) as u32);\n',
    '        push_be_u32(&mut octets, (stamp % 1_000_000_000) as u32 & 0xff00_0000);\n')],
  'whole'),
 ('Review round 2, x24: seconds and nanoseconds are added apart, and the carry is lost',
  [('ports/wg/handshake.rs',
    '        let stamp = Instant::now(host).duration_since(self.instant_at_start) + self.duration_at_start;\n'
    '        let mut octets: Vec<u8> = Vec::new();\n'
    '        push_be_u64(&mut octets, (stamp / 1_000_000_000) as u64 + TAI64_BASE);\n'
    '        push_be_u32(&mut octets, (stamp % 1_000_000_000) as u32);\n',
    '        let run = Instant::now(host).duration_since(self.instant_at_start);\n'
    '        let start = self.duration_at_start;\n'
    '        let stamp = run + start;\n'
    '        let mut octets: Vec<u8> = Vec::new();\n'
    '        push_be_u64(&mut octets, (run / 1_000_000_000) as u64 + (start / 1_000_000_000) as u64 + TAI64_BASE);\n'
    '        push_be_u32(&mut octets, ((run % 1_000_000_000 + start % 1_000_000_000) % 1_000_000_000) as u32);\n')],
  'whole'),
 ('Review round 2, x25: the nanoseconds are written with the lowest octet first',
  [('ports/wg/handshake.rs',
    '        push_be_u32(&mut octets, (stamp % 1_000_000_000) as u32);\n',
    '        let nano = (stamp % 1_000_000_000) as u32;\n'
    '        octets.push((nano % 256) as u8);\n'
    '        octets.push((nano / 256 % 256) as u8);\n'
    '        octets.push((nano / 65536 % 256) as u8);\n'
    '        octets.push((nano / 16777216) as u8);\n')],
  'whole'),
 ('Review round 2, x26: data under any session takes the session made last into use',
  [('ports/wg/tunn.rs',
    '        hide(Journal::numbered);\n        let ghost (t0, s0, m) =',
    '        hide(Journal::numbered);\n        hide(Journal::kept);\n        let ghost (t0, s0, m) ='),
   ('ports/wg/tunn.rs',
    '        self.set_current_session(slot);\n\n        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes',
    '        // The peer is there: go on with the newest keys\n'
    '        let newest = self.session_counter.wrapping_sub(1) % N_SESSIONS;\n'
    '        let next = if self.sessions[newest].is_some() { newest } else { slot };\n'
    '        self.set_current_session(next);\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.rx_bytes')],
  'whole'),
 ('Review round 2, x27: a retry keeps the index of the attempt that it repeats, which is forgotten',
  [('ports/wg/handshake.rs',
    '        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n'
    '        self.differs(&mut local_index);\n'
    '        let local_index_val = local_index.value();\n'
    '\n'
    '        // initiator.chaining_key',
    '        // A retry has the index of the first try\n'
    '        let mut local_index = match replace(&mut self.state, HandshakeState::None) {\n'
    '            HandshakeState::InitSent(s) => s.local_index,\n'
    '            other => {\n'
    '                self.state = other;\n'
    '                self.index_table.new_index(Tracked(turn), Tracked(page))\n'
    '            }\n'
    '        };\n'
    '        self.differs(&mut local_index);\n'
    '        let local_index_val = local_index.value();\n'
    '\n'
    '        // initiator.chaining_key')],
  'whole'),
 ('Review round 2, x28: the table is emptied when it has 65536 entries, to bound its memory',
  [('ports/wg/index_table.rs',
    '        // Find a free index by guessing. See the rationale here:\n',
    '        if g.used.len() >= 65536 {\n'
    '            // Most of these are of sessions long gone\n'
    '            g.used = HashSet::new();\n'
    '        }\n'
    '        // Find a free index by guessing. See the rationale here:\n')],
  'whole'),
 ('Review round 2, x29: after 16 numbers that are all in use the next one is taken as it is',
  [('ports/wg/index_table.rs', '        loop\n            invariant\n', '        let mut tries: u8 = 0;\n        loop\n            invariant\n'),
   ('ports/wg/index_table.rs',
    '            if g.used.insert(idx) {\n',
    '            // Do not hold the lock for ever\n            if tries < 16 { tries = tries + 1; }\n            if g.used.insert(idx) || tries == 16 {\n')],
  'whole'),
 ('Review round 2, x30: a waiting packet that is longer than the MTU is thrown away, and the caller is told that no more wait',
  [('ports/wg/tunn.rs',
    '            Some(packet) => {\n                proof {\n                    octets_first(t0.packet_queue@);\n',
    '            Some(packet) => {\n'
    '                if packet.len() > tun_mtu as usize {\n'
    '                    // It does not fit any more\n'
    '                    return None;\n'
    '                }\n'
    '                proof {\n'
    '                    octets_first(t0.packet_queue@);\n')],
  'whole'),
 ('Review round 2, x31: time_since_last_handshake goes by the last run of the timers and not by the clock (contracts changed along)',
  [('ports/wg/timers.rs',
    '            r matches Some(d) ==> d == elapsed(host.clock(), self.s().zero, self.s().clock) - self.s().established,\n'
    '    {\n'
    '        let current_session = self.current;\n',
    '            r matches Some(d) ==> d == self.s().clock - self.s().established,\n    {\n        let current_session = self.current;\n'),
   ('ports/wg/timers.rs',
    '            let duration_since_tun_start = self.timers.now(host);\n',
    '            let duration_since_tun_start = self.timers.get(TimeCurrent);\n'),
   ('ports/wg/tunn.rs',
    '            r.0 matches Some(d) ==> d == elapsed(host.clock(), self.s().zero, self.s().clock) - self.s().established,\n',
    '            r.0 matches Some(d) ==> d == self.s().clock - self.s().established,\n')],
  'whole'),
 ("Review round 2, x34: the host's `now` may go back (contract of the trait changed along), so that a host can give the wall clock for it",
  [('ports/wg/host.rs',
    '            old(self).clock() <= t, self.clock() == t, t < horizon(), self.looks()',
    '            self.clock() == t, t < horizon(), self.looks()')],
  'whole'),
 ('Review round 2, x35: the session in use is not dropped for its age, so that traffic goes on until another replaces it (the definition of what the timers '
  'leave changed along)',
  [('ports/wg/timers.rs',
    '            if time_now - self.timers.session_timers[i] > REJECT_AFTER_TIME {\n                // Forget about expired sessions\n',
    '            if time_now - self.timers.session_timers[i] > REJECT_AFTER_TIME && i != self.current % N_SESSIONS {\n'
    '                // Forget about expired sessions, but not the one in use\n'),
   ('ports/wg/timers.rs',
    '                let gone = time_now - b[k] > REJECT_AFTER_TIME;\n',
    '                let gone = time_now - b[k] > REJECT_AFTER_TIME && k != self.current as int % 8;\n'),
   ('ports/wg/ring.rs',
    '    if now - t > session_age() { b is None && u == now } else { b == a && u == t }\n',
    '    now - t > session_age() && b is None && u == now || b == a && u == t\n')],
  'whole'),
 ('Added after review round 2: sixteen indices are made, the least is kept and the others are given back (contracts changed along)',
  [('ports/wg/handshake.rs',
    '        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n'
    '        self.differs(&mut local_index);\n'
    '        let local_index_val = local_index.value();\n'
    '\n'
    '        // initiator.chaining_key',
    "        // Small indices keep the host's array short\n"
    '        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n'
    '        for i in 0..15u32\n'
    '            invariant\n'
    '                local_index.wf(), local_index.table.id() == self.index_table.id(), !turn.holds(), *turn == *old(turn), page.id() == '
    'self.index_table.id().book,\n'
    '                *self == (Handshake { ..*old(self) }), self.wf(),\n'
    '        {\n'
    '            let other = self.index_table.new_index(Tracked(turn), Tracked(page));\n'
    '            if other.value() < local_index.value() {\n'
    '                replace(&mut local_index, other).free(Tracked(turn));\n'
    '            } else {\n'
    '                other.free(Tracked(turn));\n'
    '            }\n'
    '        }\n'
    '        self.differs(&mut local_index);\n'
    '        let local_index_val = local_index.value();\n'
    '\n'
    '        // initiator.chaining_key'),
   ('ports/wg/handshake.rs', 'host.dates() == old(host).dates(), drew(*old(page), *page, r.0.sender_idx),\n', 'host.dates() == old(host).dates(),\n')],
  'whole'),
 ('Added after review round 2: the loss estimate also has room for the octets of what was lost: the type of a field that was there before',
  [('ports/wg/session.rs', '    pub receive_cnt: u64,\n', '    pub receive_cnt: (u64, Vec<u8>),\n')],
  'gate'),
 ('Added after review round 2: a second way to make a tuning: `From` a number of seconds',
  [('ports/wg/timers.rs',
    'pub struct Timers {\n',
    'impl From<u64> for TimerParams {\n'
    '    fn from(s: u64) -> (p: TimerParams) {\n'
    '        let mut p = TimerParams::default();\n'
    '        p.rekey_timeout = RangeInclusive { start: s as u128, end: s as u128 };\n'
    '        p\n'
    '    }\n'
    '}\n'
    '\n'
    'pub struct Timers {\n')],
  'gate'),
 ('Added after review round 2: a secret can be copied: `Clone` is derived for StaticSecret',
  [('ports/wg/x25519.rs', 'pub struct StaticSecret(pub [u8; 32]);', '#[derive(Clone, Copy)]\npub struct StaticSecret(pub [u8; 32]);')],
  'gate'),
 ('Added after review round 2: a global variable',
  [('ports/wg/tunn.rs', '/// What the caller chose for a tunnel:', 'pub exec static LAST: u64 = 0;\n\n/// What the caller chose for a tunnel:')],
  'gate'),
 ('Added after review round 2: a public constant whose value is said nowhere else',
  [('ports/wg/packet.rs', '    pub const LEN: usize = 92;\n', '    pub const LEN: usize = 92;\n    pub const MAC: usize = 32;\n')],
  'gate'),
 ('Added after review round 2: the time of day is asked for with every initiation, and not used',
  [('ports/wg/tunn.rs',
    '        let starting_new_handshake = !self.handshake.is_in_progress();\n',
    '        let _ = host.system_time();\n        let starting_new_handshake = !self.handshake.is_in_progress();\n'), INIT_HINT],
  'whole'),
 ('Added after review round 2: a caller that asks for a handshake while one is under way gets nothing, and the retry is put off (contract changed along)',
  [('ports/wg/tunn.rs', '            r is None ==> *self == *old(self), self.stays(*old(self)),\n', '            self.stays(*old(self)),\n'),
   ('ports/wg/tunn.rs',
    '        if self.handshake.is_in_progress() && !force_resend {\n            proof { did_nothing',
    '        if self.handshake.is_in_progress() && !force_resend {\n'
    '            self.update_rekey_timeout();\n'
    '            proof { self.ticked_ok(t0); did_nothing')],
  'whole'),
 ('Added after review round 2: a preshared key that the caller sets is not kept while a handshake is under way (contracts changed along)',
  [('ports/wg/tunn.rs',
    'self.went(*old(self), *host, *host), self.settings() == (Settings { shared: preshared_key, ..old(self).settings() }),\n'
    '            self.done(*old(self)) == seq![Event::SetPsk { psk: match preshared_key { Some(k) => k@, None => zeros(32) } }],\n'
    '            self.journal.did(old(self).journal, seq![Event::SetPsk { psk: match preshared_key { Some(k) => k@, None => zeros(32) } }]), self.stays(*old(self)),\n'
    '    {\n'
    '        self.handshake.set_preshared_key(preshared_key);\n',
    'self.went(*old(self), *host, *host), self.timers.same_settings(old(self).timers),\n'
    '            self.done(*old(self)).len() == 1 && self.done(*old(self))[0] is SetPsk, self.stays(*old(self)),\n'
    '    {\n'
    '        // Not in the middle of a handshake\n'
    '        if !self.handshake.is_in_progress() {\n'
    '            self.handshake.set_preshared_key(preshared_key);\n'
    '        }\n')],
  'whole'),
 ('Added after review round 2: stats() reads the clock until it has moved (contract changed along)',
  [('ports/wg/tunn.rs',
    '            self.ready(*host), only_looked(*old(host), *host, 1), r.0 is Some == (self.s().current is Some),\n',
    '            self.ready(*host), old(host).clock() <= host.clock(), host.drawn() == old(host).drawn(), host.dates() == old(host).dates(), r.0 is Some == '
    '(self.s().current is Some),\n'),
   ('ports/wg/tunn.rs',
    '        let time = self.time_since_last_handshake(host);\n',
    '        let ghost h0 = *host;\n        let _ = self.time_since_last_handshake(host);\n        let time = self.time_since_last_handshake(host);\n')],
  'whole'),
 ('Added after review round 2: a second way to make a tuning, behind a comment that looks like the beginning of one of several lines',
  [('ports/wg/timers.rs',
    'pub struct Timers {\n',
    '/// See timers/*.rs\n'
    'impl From<u64> for TimerParams { fn from(s: u64) -> (p: TimerParams) { TimerParams::default() } }\n'
    '/// See timers.rs */\n'
    'pub struct Timers {\n')],
  'gate'),
 ('Added after review round 2: a second way to make a tuning, in the middle of a line',
  [('ports/wg/timers.rs',
    'pub struct Timers {\n',
    'spec fn one() -> nat { 1 } impl From<u64> for TimerParams { fn from(s: u64) -> (p: TimerParams) { TimerParams::default() } }\n'
    '\n'
    'pub struct Timers {\n')],
  'gate')]

CASES += [('Review round 3, y01: the ring has two places in use, not eight',
  [('ports/wg/tunn.rs',
    '        let mut slot = self.session_counter % N_SESSIONS;\n'
    '        self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        if slot == self.current % N_SESSIONS {\n'
    '            slot = self.session_counter % N_SESSIONS;\n'
    '            self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        }\n'
    '        slot\n',
    '        // Two places are enough\n        let slot: usize = if self.current % N_SESSIONS == 0 { 1 } else { 0 };\n        slot\n')],
  'whole'),
 ('Review round 3, y02: the time of the next persistent keepalive is kept where the time of the last packet was, and the interval is still added to it '
  '(`Timers::wf` and the contract of `timer_tick` changed along)',
  [('ports/wg/timers.rs',
    '                self.timers.want_handshake = None;\n'
    '                self.timers.persistent_keepalive_due = false;\n'
    '\n'
    '                // Reset persistent keepalive timer for any authenticated packet\n'
    '                // Ref: https://github.com/torvalds/linux/blob/9716c086c8e8b141d35aa61f2e96a2e83de212a7/drivers/net/wireguard/timers.c#L215-L220\n'
    '                self.timers.set(TimePersistentKeepalive, time);\n',
    '                self.timers.want_handshake = None;\n'
    '                self.timers.persistent_keepalive_due = false;\n'
    '\n'
    '                // The next persistent keepalive is one interval after any authenticated packet\n'
    '                let next = match self.timers.persistent_keepalive { Some(every) => time.saturating_add(every), None => time };\n'
    '                self.timers.set(TimePersistentKeepalive, next);\n'),
   ('ports/wg/timers.rs',
    '                self.timers.want_keepalive = None;\n'
    '                self.timers.persistent_keepalive_due = false;\n'
    '\n'
    '                // Reset persistent keepalive timer for any authenticated packet\n'
    '                // Ref: https://github.com/torvalds/linux/blob/9716c086c8e8b141d35aa61f2e96a2e83de212a7/drivers/net/wireguard/timers.c#L215-L220\n'
    '                self.timers.set(TimePersistentKeepalive, time);\n',
    '                self.timers.want_keepalive = None;\n'
    '                self.timers.persistent_keepalive_due = false;\n'
    '\n'
    '                // The next persistent keepalive is one interval after any authenticated packet\n'
    '                let next = match self.timers.persistent_keepalive { Some(every) => time.saturating_add(every), None => time };\n'
    '                self.timers.set(TimePersistentKeepalive, next);\n'),
   ('ports/wg/timers.rs',
    '        &&& forall|i: int| 0 <= i < 9 ==> #[trigger] self.timers@[i] <= self.timers@[0]\n',
    '        &&& forall|i: int| 0 <= i < 8 ==> #[trigger] self.timers@[i] <= self.timers@[0]\n'),
   ('ports/wg/timers.rs',
    '(timer_name is TimeLastPacketReceived || timer_name is TimeLastPacketSent) { old(self).timers.at(TimeCurrent) }\n',
    '(timer_name is TimeLastPacketReceived || timer_name is TimeLastPacketSent) { self.timers.at(n) }\n')],
  'whole'),
 ('Review round 3, y31: the responder leaves the tag of a first empty packet, with nonce 0, in the state `InitReceived` of the handshake, a public field, for '
  'the caller to send along with the response (`HandshakeState::wf` and two contracts changed along)',
  [('ports/wg/handshake.rs',
    '        &&& !(self is InitReceived)\n        &&& self matches HandshakeState::InitSent(s) ==>',
    '        &&& self matches HandshakeState::InitSent(s) ==>'),
   ('ports/wg/handshake.rs',
    '        !matches!(self.state, HandshakeState::None | HandshakeState::Expired)\n',
    '        matches!(self.state, HandshakeState::InitSent(_))\n'),
   ('ports/wg/handshake.rs',
    '        &&& self.wf() && self.same_party(old) && self.state is None && self.previous == old.state && self.last_rtt == old.last_rtt\n',
    '        &&& self.wf() && self.same_party(old) && self.state is InitReceived && self.previous == old.state && self.last_rtt == old.last_rtt\n'),
   ('ports/wg/handshake.rs',
    '            self.wf(), self.same_party(*old(self)), self.state is None, self.previous == old(self).previous,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,\n'
    '            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((r.0',
    '            self.wf(), self.same_party(*old(self)), self.state is InitReceived, self.previous == old(self).previous,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,\n'
    '            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((r.0'),
   ('ports/wg/handshake.rs',
    '        self.init_mac1_and_mac2_resp::<H>(&mut resp, local_index_val);\n\n        (resp, Session::new(',
    '        self.init_mac1_and_mac2_resp::<H>(&mut resp, local_index_val);\n'
    '\n'
    '        // Save a round trip: a keepalive with counter 0 is ready, for the caller to send right after the response\n'
    '        let first = H::seal(&temp3, counter_nonce(0), no_aad().as_slice(), no_aad().as_slice());\n'
    '        let mut hash = [0u8; 32];\n'
    '        for i in 0..16usize\n'
    '            invariant first@.len() == 16,\n'
    '        {\n'
    '            hash[i] = first[i];\n'
    '        }\n'
    '        self.state = HandshakeState::InitReceived { hash, chaining_key, peer_ephemeral_public, peer_index };\n'
    '\n'
    '        (resp, Session::new(')],
  'whole'),
 ('Review round 3, y32: after answering, the handshake stays in the state `InitReceived` with the last chaining key, from which both transport keys follow '
  '(`HandshakeState::wf` and two contracts changed along)',
  [('ports/wg/handshake.rs',
    '        &&& !(self is InitReceived)\n        &&& self matches HandshakeState::InitSent(s) ==>',
    '        &&& self matches HandshakeState::InitSent(s) ==>'),
   ('ports/wg/handshake.rs',
    '        !matches!(self.state, HandshakeState::None | HandshakeState::Expired)\n',
    '        matches!(self.state, HandshakeState::InitSent(_))\n'),
   ('ports/wg/handshake.rs',
    '        &&& self.wf() && self.same_party(old) && self.state is None && self.previous == old.state && self.last_rtt == old.last_rtt\n',
    '        &&& self.wf() && self.same_party(old) && self.state is InitReceived && self.previous == old.state && self.last_rtt == old.last_rtt\n'),
   ('ports/wg/handshake.rs',
    '            self.wf(), self.same_party(*old(self)), self.state is None, self.previous == old(self).previous,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,\n'
    '            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((r.0',
    '            self.wf(), self.same_party(*old(self)), self.state is InitReceived, self.previous == old(self).previous,\n'
    '            self.last_handshake_timestamp == old(self).last_handshake_timestamp, self.last_rtt == old(self).last_rtt,\n'
    '            self.cookies.cookie() == old(self).cookies.cookie(), self.cookies.asked() == Some((r.0'),
   ('ports/wg/handshake.rs',
    '        self.init_mac1_and_mac2_resp::<H>(&mut resp, local_index_val);\n\n        (resp, Session::new(',
    '        self.init_mac1_and_mac2_resp::<H>(&mut resp, local_index_val);\n'
    '\n'
    '        // Kept until the next handshake, in case the initiation comes again\n'
    '        self.state = HandshakeState::InitReceived { hash, chaining_key, peer_ephemeral_public, peer_index };\n'
    '\n'
    '        (resp, Session::new(')],
  'whole'),
 ('Review round 3, y03: after a jump ahead of 8192 or more the window is cleared, and the counter just taken is not marked in it',
  [('ports/wg/session.rs',
    '            proof { all_clear(self.bitmap@); }\n        } else {\n',
    '            proof { all_clear(self.bitmap@); }\n            self.next = counter + 1;\n            return Ok(());\n        } else {\n')],
  'whole'),
 ('Review round 3, y04: a packet that comes late moves the end of the window back to it (contract of `mark_did_receive` changed along)',
  [('ports/wg/session.rs',
    '            self.set_bit(counter);\n            return Ok(());\n        }\n        // Packets where dropped',
    '            self.set_bit(counter);\n            self.next = counter + 1;\n            return Ok(());\n        }\n        // Packets where dropped'),
   ('ports/wg/session.rs',
    '                && self.next == if counter >= old(self).next { counter + 1 } else { old(self).next as int },\n',
    '                && self.next == counter + 1,\n')],
  'whole'),
 ('Review round 3, y05: the receiver looks at the limit only for the session in use, not for the one before',
  [('ports/wg/session.rs',
    '        packet: WgData,\n        Ghost(x): Ghost<model::Session>,\n',
    '        packet: WgData,\n        in_use: bool,\n        Ghost(x): Ghost<model::Session>,\n'),
   ('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n',
    '        if in_use && counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n'),
   ('ports/wg/tunn.rs',
    '        let decapsulated_packet = match &mut self.sessions[slot] {\n'
    '            Some(session) => match session.receive_packet_data::<H>(packet, Ghost(x)) {\n',
    '        let in_use = slot == self.current % N_SESSIONS;\n'
    '        let decapsulated_packet = match &mut self.sessions[slot] {\n'
    '            Some(session) => match session.receive_packet_data::<H>(packet, in_use, Ghost(x)) {\n')],
  'whole'),
 ('Review round 3, y06: a message with a counter at the limit ends its session at once, before anything shows that the peer sent it',
  [('ports/wg/tunn.rs',
    '                Err(e) => {\n'
    '                    assert(self.sessions =~= t0.sessions);\n'
    '                    return Err(e);\n'
    '                }\n'
    '            },\n'
    '            None => vstd',
    '                Err(e) => {\n'
    '                    assert(self.sessions =~= t0.sessions);\n'
    '                    if matches!(e, WireGuardError::ConnectionExpired) {\n'
    '                        // The session is spent: nothing more can be received under it\n'
    '                        proof { self.indices_held(s0.sessions); }\n'
    '                        if let Some(old) = self.sessions[slot].take() {\n'
    '                            old.free(Tracked(self.turn.borrow_mut()));\n'
    '                        }\n'
    '                    }\n'
    '                    return Err(e);\n'
    '                }\n'
    '            },\n'
    '            None => vstd')],
  'whole'),
 ("Review round 3, y07: a packet that the caller sends raw gives its number back: cover traffic is not to use up the counter (the port's own calls use the "
  'function under it)',
  [('ports/wg/tunn.rs',
    '    pub fn encapsulate_with_session<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)\n',
    '    fn encapsulate<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)\n'),
   ('ports/wg/tunn.rs',
    '        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {\n            Ok(encapsulated_packet) => {\n',
    '        match self.encapsulate::<H>(packet, Ghost(from)) {\n            Ok(encapsulated_packet) => {\n'),
   ('ports/wg/tunn.rs',
    '    /// Process an incoming WireGuard packet from the network.\n',
    '    /// Encapsulate a packet as it is.\n'
    '    pub fn encapsulate_with_session<H: Host>(&mut self, packet: Packet, Ghost(from): Ghost<From>) -> (r: Result<WgData, Packet>)\n'
    '        requires old(self).taking(from), plain(old(self).s(), from) == packet@,\n'
    '        ensures\n'
    '            can_send(old(self).s()) ==> (r matches Ok(d) && self.ok() && self.journal.did(old(self).journal, seq![Event::Send { from }])\n'
    '                && outputs(old(self).s(), Event::Send { from }) == seq![Msg::Net(Wire::Data(d@))] && self.s().seen == old(self).s().seen\n'
    '                && self.handshake.index_table.id() == old(self).handshake.index_table.id() && self.settings() == old(self).settings()),\n'
    '            !can_send(old(self).s()) ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),\n'
    '    {\n'
    '        let r = self.encapsulate::<H>(packet, Ghost(from));\n'
    '        if r.is_ok() {\n'
    '            // Cover traffic does not use up the numbers of the session\n'
    '            let slot = self.current % N_SESSIONS;\n'
    '            if let Some(ref mut session) = self.sessions[slot] {\n'
    '                if session.sending_key_counter > 0 {\n'
    '                    session.sending_key_counter -= 1;\n'
    '                }\n'
    '            }\n'
    '        }\n'
    '        r\n'
    '    }\n'
    '\n'
    '    /// Process an incoming WireGuard packet from the network.\n')],
  'whole'),
 ('Review round 3, y08: the nonce holds only the low 32 bits of the counter, for sending and for receiving',
  [('ports/wg/session.rs',
    '        let nonce = counter_nonce(sending_key_counter);\n',
    '        let nonce = counter_nonce(sending_key_counter as u32 as u64);\n'),
   ('ports/wg/session.rs',
    '        let nonce = counter_nonce(packet.header.counter);\n',
    '        let nonce = counter_nonce(packet.header.counter as u32 as u64);\n')],
  'whole'),
 ('Review round 3, y09: the limit is for packets that hold something: a keepalive goes out all the same, so that the peer does not give up',
  [('ports/wg/session.rs',
    '        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {\n',
    '        if self.sending_key_counter >= REJECT_AFTER_MESSAGES && packet.buf.len() > 0 {\n'),
   ('ports/wg/session.rs', '        self.sending_key_counter += 1;\n', '        self.sending_key_counter = self.sending_key_counter.wrapping_add(1);\n')],
  'whole'),
 ('Review round 3, y10: at the limit the send counter starts again at 0',
  [('ports/wg/session.rs',
    '        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {\n            return Err(packet);\n        }\n',
    '        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {\n            // Start over\n            self.sending_key_counter = 0;\n        }\n')],
  'whole'),
 ('Review round 3, y11: two timestamps are compared part by part: a greater number of nanoseconds is enough',
  [('ports/wg/handshake.rs',
    '        (self.secs > other.secs) || ((self.secs == other.secs) && (self.nano > other.nano))\n',
    '        (self.secs > other.secs) || (self.nano > other.nano)\n')],
  'whole'),
 ('Review round 3, y12: a new preshared key forgets the greatest timestamp, as if the peer were a new one (contract changed along)',
  [('ports/wg/handshake.rs',
    '            self.stamper == old(self).stamper, self.cookies == old(self).cookies, self.last_handshake_timestamp == old(self).last_handshake_timestamp,\n'
    '            self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        self.params.set_preshared_key(preshared_key);\n',
    '            self.stamper == old(self).stamper, self.cookies == old(self).cookies, self.latest() == 0, self.last_rtt == old(self).last_rtt,\n'
    '    {\n'
    '        self.params.set_preshared_key(preshared_key);\n'
    '        self.last_handshake_timestamp = Tai64N::zero();\n')],
  'whole'),
 ("Review round 3, y13: a reset sets the stamper's start to now, and leaves the time of day that it began with",
  [('ports/wg/tunn.rs',
    '        proof { self.indices_held(s0.sessions); }\n        self.clear_all(host);\n        self.handshake.reset(',
    '        proof { self.indices_held(s0.sessions); }\n'
    '        // All clocks start again\n'
    '        self.handshake.stamper.instant_at_start = super::time::Instant::now(host);\n'
    '        self.clear_all(host);\n'
    '        self.handshake.reset(')],
  'whole'),
 ('Review round 3, y14: an initiation is stamped with the time of the last run of the timers, not with the clock (contracts changed along)',
  [('ports/wg/handshake.rs',
    '    pub(super) fn stamp<H: Host>(&self, host: &mut H) -> (r: [u8; 12])\n'
    '        requires self.wf(),\n'
    '        ensures r@ == tai64n(self.date(host.clock())), host.clock() < horizon(), only_looked(*old(host), *host, 1),\n',
    '    pub(super) fn stamp(&self, at: Instant) -> (r: [u8; 12])\n'
    '        requires self.wf(), at.t < horizon(),\n'
    '        ensures r@ == tai64n(self.date(at.t as nat)),\n'),
   ('ports/wg/handshake.rs',
    '        let stamp = Instant::now(host).duration_since(self.instant_at_start) + self.duration_at_start;\n',
    '        let stamp = at.duration_since(self.instant_at_start) + self.duration_at_start;\n'),
   ('ports/wg/handshake.rs',
    '    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, Tracked(turn)',
    '    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, at: Instant, Tracked(turn)'),
   ('ports/wg/handshake.rs',
    '        requires old(self).wf(), !old(turn).holds(), old(page).id() == old(self).index_table.id().book,\n'
    '        ensures\n'
    '            *turn == *old(turn),\n'
    '            old(host).clock() <= r.1@ <= host.clock(), host.drawn()',
    '        requires old(self).wf(), !old(turn).holds(), old(page).id() == old(self).index_table.id().book, at.t < horizon(),\n'
    '        ensures\n'
    '            *turn == *old(turn),\n'
    '            old(host).clock() <= host.clock(), r.1@ == at.t, host.drawn()'),
   ('ports/wg/handshake.rs',
    '        let timestamp = self.stamper.stamp(host);\n        let ghost reading = host.clock();\n',
    '        let timestamp = self.stamper.stamp(at);\n        let ghost reading = at.t as nat;\n'),
   ('ports/wg/tunn.rs',
    '        let (packet, Ghost(reading)) = self.handshake.format_handshake_initiation(host, Tracked(',
    '        // The time of the timers, so that all of it goes by one clock\n'
    '        let t = self.timers.time_started.t.saturating_add(self.timers.get(TimeCurrent));\n'
    '        let at = super::time::Instant { t: if t < 0x2000_0000_0000_0000 * 1_000_000_000 { t } else { 0 } };\n'
    '        let (packet, Ghost(reading)) = self.handshake.format_handshake_initiation(host, at, Tracked(')],
  'whole'),
 ('Review round 3, y15: the stamper takes the steady clock to have started when the tunnel was opened: it does not read it (contracts changed along)',
  [('ports/wg/handshake.rs',
    '            s.wf(), old(host).clock() <= s.instant_at_start.t, host.clock() == s.instant_at_start.t, host.drawn() == old(host).drawn(),\n'
    '            host.dates() == old(host).dates().push(s.duration_at_start as nat), host.looks() == old(host).looks() + 1,\n',
    '            s.wf(), s.instant_at_start.t == 0, host.clock() == old(host).clock(), host.drawn() == old(host).drawn(),\n'
    '            host.dates() == old(host).dates().push(s.duration_at_start as nat), host.looks() == old(host).looks(),\n'),
   ('ports/wg/handshake.rs', '            instant_at_start: Instant::now(host),\n', '            instant_at_start: Instant { t: 0 },\n'),
   ('ports/wg/handshake.rs',
    '            old(host).clock() <= h.stamper.instant_at_start.t, host.clock() == h.stamper.instant_at_start.t, host.drawn() == old(host).drawn(),\n'
    '            host.dates() == old(host).dates().push(h.stamper.duration_at_start as nat), host.looks() == old(host).looks() + 1,\n',
    '            h.stamper.instant_at_start.t == 0, host.clock() == old(host).clock(), host.drawn() == old(host).drawn(),\n'
    '            host.dates() == old(host).dates().push(h.stamper.duration_at_start as nat), host.looks() == old(host).looks(),\n')],
  'whole'),
 ('Review round 3, y16: the time of day is cut to whole seconds when a tunnel is opened (contracts of the three constructors changed along)',
  [('ports/wg/handshake.rs',
    '            s.wf(), old(host).clock() <= s.instant_at_start.t, host.clock() == s.instant_at_start.t, host.drawn() == old(host).drawn(),\n'
    '            host.dates() == old(host).dates().push(s.duration_at_start as nat),',
    '            s.wf(), old(host).clock() <= s.instant_at_start.t, host.clock() == s.instant_at_start.t, host.drawn() == old(host).drawn(),\n'
    '            host.dates().len() == old(host).dates().len() + 1, host.dates().drop_last() == old(host).dates(),'),
   ('ports/wg/handshake.rs',
    '        TimeStamper {\n            duration_at_start: host.system_time(),\n            instant_at_start: Instant::now(host),\n        }\n',
    '        let now = host.system_time();\n'
    '        assert(host.dates().drop_last() =~= old(host).dates());\n'
    '        TimeStamper {\n'
    '            duration_at_start: now - now % 1_000_000_000,\n'
    '            instant_at_start: Instant::now(host),\n'
    '        }\n'),
   ('ports/wg/handshake.rs',
    '            host.dates() == old(host).dates().push(h.stamper.duration_at_start as nat),',
    '            host.dates().len() == old(host).dates().len() + 1, host.dates().drop_last() == old(host).dates(),'),
   ('ports/wg/tunn.rs',
    '            host.dates() == old(host).dates().push((t.journal.events()[0]->wall)),',
    '            host.dates().len() == old(host).dates().len() + 1, host.dates().drop_last() == old(host).dates(),')],
  'whole'),
 ('Review round 3, y17: an empty packet goes out under the newest session, confirmed or not',
  [('ports/wg/tunn.rs',
    '        let current = self.current;\n        let ghost slot = current as int % 8;\n',
    '        // A keepalive goes out under the newest session\n'
    '        let current = if packet.is_empty() { self.newest_slot() } else { self.current };\n'
    '        let ghost slot = current as int % 8;\n'),
   ('ports/wg/tunn.rs',
    '    /// Process an incoming WireGuard packet from the network.\n',
    '    /// The slot of the session made last.\n'
    '    fn newest_slot(&self) -> (slot: usize)\n'
    '        ensures slot < 8,\n'
    '    {\n'
    '        let mut slot = self.current % N_SESSIONS;\n'
    '        for i in 0..N_SESSIONS\n'
    '            invariant N_SESSIONS == 8, slot < 8,\n'
    '        {\n'
    '            if self.sessions[i].is_some() && self.timers.session_timers[i] > self.timers.session_timers[slot] {\n'
    '                slot = i;\n'
    '            }\n'
    '        }\n'
    '        slot\n'
    '    }\n'
    '\n'
    '    /// Process an incoming WireGuard packet from the network.\n'),
   ('ports/wg/tunn.rs',
    'r == Err::<WgData, Packet>(packet) && *self == *old(self),\n    {\n        hide(Journal::numbered);\n',
    'r == Err::<WgData, Packet>(packet) && *self == *old(self),\n'
    '    {\n'
    '        hide(Journal::numbered);\n'
    '        hide(run);\n'
    '        hide(legal);\n'
    '        hide(outs);\n'
    '        hide(in_turn);\n'
    '        hide(can);\n')],
  'whole'),
 ('Review round 3, y18: when the session in use is dropped for its age, another that is there takes its place, confirmed or not',
  [('ports/wg/timers.rs',
    '            still_timely(t0.handshake, self.handshake, h0.clock(), h1.clock());\n        }\n\n        // Load timers only once:\n',
    '            still_timely(t0.handshake, self.handshake, h0.clock(), h1.clock());\n'
    '        }\n'
    '        let ghost aged = *self;\n'
    '        self.replace_current();\n'
    '\n'
    '        // Load timers only once:\n'),
   ('ports/wg/timers.rs',
    '    /// Update the tunnel timers\n',
    '    /// If the session in use is gone, go on with another.\n'
    '    fn replace_current(&mut self)\n'
    '        ensures\n'
    '            *self == (Tunn { current: self.current, ..*old(self) }),\n'
    '            old(self).sessions@[old(self).current as int % 8] is Some ==> *self == *old(self),\n'
    '            self.current != old(self).current ==> self.sessions@[self.current as int % 8] is Some,\n'
    '    {\n'
    '        if self.sessions[self.current % N_SESSIONS].is_some() {\n'
    '            return;\n'
    '        }\n'
    '        for i in 0..N_SESSIONS\n'
    '            invariant N_SESSIONS == 8, *self == (Tunn { current: self.current, ..*old(self) }), old(self).sessions@[old(self).current as int % 8] is '
    'None,\n'
    '                self.current != old(self).current ==> self.sessions@[self.current as int % 8] is Some,\n'
    '        {\n'
    '            if self.sessions[i].is_some() {\n'
    '                self.current = i;\n'
    '            }\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// Update the tunnel timers\n')],
  'whole'),
 ('Review round 3, y19: a data message takes its session into use before it is opened',
  [('ports/wg/tunn.rs',
    '        let decapsulated_packet = match &mut self.sessions[slot] {\n'
    '            Some(session) => match session.receive_packet_data::<H>(packet, Ghost(x)) {\n',
    '        self.set_current_session(slot);\n'
    '        let decapsulated_packet = match &mut self.sessions[slot] {\n'
    '            Some(session) => match session.receive_packet_data::<H>(packet, Ghost(x)) {\n'),
   ('ports/wg/tunn.rs',
    '        self.set_current_session(slot);\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.rx_bytes = self.rx_bytes.wrapping_add(decapsulated',
    '        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes = self.rx_bytes.wrapping_add(decapsulated')],
  'whole'),
 ('Review round 3, y20: an index has 24 bits, so that the host can keep the number of a thread in the upper eight',
  [('ports/wg/index_table.rs', '            let idx = Self::next_id(&mut g.rng);\n', '            let idx = Self::next_id(&mut g.rng) & 0x00ff_ffff;\n')],
  'whole'),
 ('Review round 3, y21: if the number that was drawn is taken, the number after it is tried first, not a new random one',
  [('ports/wg/index_table.rs',
    '            let idx = Self::next_id(&mut g.rng);\n            let ghost before = g.used@;\n',
    '            let idx = Self::next_id(&mut g.rng);\n'
    '            let ghost before = g.used@;\n'
    '            // If it is taken, the one after it will do\n'
    '            let idx = if g.used.contains(&idx) { idx.wrapping_add(1) } else { idx };\n')],
  'whole'),
 ('Review round 3, y22: a cookie says that the peer dropped our message, so the index of that message is given back, while the attempt or the session that has '
  'it stays',
  [('ports/wg/index_table.rs',
    '    /// Check if an index is already in the table. It is, if somebody has it.\n',
    '    /// Give an index back by its number.\n'
    '    pub(super) fn release(&self, index: u32, Tracked(turn): Tracked<&mut Turn>)\n'
    '        requires !old(turn).holds(),\n'
    '        ensures *turn == *old(turn),\n'
    '    {\n'
    '        let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '        g.used.remove(&index);\n'
    '        lock.unlock(g, Tracked(turn));\n'
    '        proof { Turn::two(*turn, *old(turn)); }\n'
    '    }\n'
    '\n'
    '    /// Check if an index is already in the table. It is, if somebody has it.\n'),
   ('ports/wg/tunn.rs',
    '        self.handshake.receive_cookie_reply::<H>(p)?;\n',
    '        self.handshake.receive_cookie_reply::<H>(p)?;\n'
    '        // The peer dropped the message that this is for: its index is free\n'
    '        self.handshake.index_table.release(p.receiver_idx, Tracked(self.turn.borrow_mut()));\n')],
  'whole'),
 ('Review round 3, y23: a reset of one tunnel empties the table of indices: after a suspension all sessions are over anyway',
  [('ports/wg/index_table.rs',
    '    /// Check if an index is already in the table. It is, if somebody has it.\n',
    '    /// Forget every index.\n'
    '    pub(super) fn clear(&self, Tracked(turn): Tracked<&mut Turn>)\n'
    '        requires !old(turn).holds(),\n'
    '        ensures *turn == *old(turn),\n'
    '    {\n'
    '        let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '        g.used = HashSet::new();\n'
    '        lock.unlock(g, Tracked(turn));\n'
    '        proof { Turn::two(*turn, *old(turn)); }\n'
    '    }\n'
    '\n'
    '    /// Check if an index is already in the table. It is, if somebody has it.\n'),
   ('ports/wg/handshake.rs',
    '        replace(&mut self.state, HandshakeState::None).free(Tracked(turn));\n    }\n\n    // [port, T11] [port, T14]\n    pub(super) fn is_expired(',
    '        replace(&mut self.state, HandshakeState::None).free(Tracked(turn));\n'
    '        self.index_table.clear(Tracked(turn));\n'
    '    }\n'
    '\n'
    '    // [port, T11] [port, T14]\n    pub(super) fn is_expired(')],
  'whole'),
 ('Review round 3, y24: a retry of a handshake uses the ephemeral key of the attempt that it repeats (contracts changed along)',
  [('ports/wg/handshake.rs',
    'Tracked(page): Tracked<&mut Page>) -> (r: (WgHandshakeInit, Ghost<nat>))\n',
    'Tracked(page): Tracked<&mut Page>) -> (r: (WgHandshakeInit, Ghost<(nat, Bytes)>))\n'),
   ('ports/wg/handshake.rs',
    '            old(host).clock() <= r.1@ <= host.clock(), host.drawn() == old(host).drawn().push(host.drawn().last()), r.1@ < horizon(),\n',
    '            old(host).clock() <= r.1@.0 <= host.clock(), r.1@.0 < horizon(),\n'
    '            old(self).trying() is None ==> host.drawn() == old(host).drawn().push(r.1@.1), old(self).trying() is Some ==> host.drawn() == '
    'old(host).drawn(),\n'),
   ('ports/wg/handshake.rs',
    '            self.offered(*old(self), r.0, host.drawn().last(), r.1@), self.state->InitSent_0.time_sent.t == host.clock(),\n',
    '            self.offered(*old(self), r.0, r.1@.1, r.1@.0), self.state->InitSent_0.time_sent.t == host.clock(),\n'),
   ('ports/wg/handshake.rs',
    '        // initiator.ephemeral_private = DH_GENERATE()\n        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);\n',
    '        // initiator.ephemeral_private = DH_GENERATE(), once for each handshake\n'
    '        let ephemeral_private = match &self.state {\n'
    '            HandshakeState::InitSent(s) => x25519::StaticSecret(s.ephemeral_private.0),\n'
    '            _ => x25519::ReusableSecret::random_from_rng(host),\n'
    '        };\n'),
   ('ports/wg/handshake.rs', '        (handshake, Ghost(reading))\n', '        (handshake, Ghost((reading, secret)))\n'),
   ('ports/wg/tunn.rs',
    '        let (packet, Ghost(reading)) = self.handshake.format_handshake_initiation(host,',
    '        let (packet, Ghost(got)) = self.handshake.format_handshake_initiation(host,'),
   ('ports/wg/tunn.rs',
    '        let ghost e = Event::Initiate { index: packet.sender_idx, secret: host.drawn().last(), reading, lost };\n',
    '        let ghost e = Event::Initiate { index: packet.sender_idx, secret: got.1, reading: got.0, lost };\n')],
  'whole'),
 ('Review round 3, y25: an index is drawn and given back before an initiation is looked at, to see that there is one left',
  [('ports/wg/tunn.rs',
    '        let n_bytes = WgHandshakeInit::LEN;\n        let ghost m = p@;\n',
    '        let n_bytes = WgHandshakeInit::LEN;\n'
    '        let ghost m = p@;\n'
    '        // Without a free index there is no use in doing the work\n'
    '        let spare = self.handshake.index_table.new_index(Tracked(self.turn.borrow_mut()), Tracked(self.journal.page.borrow_mut()));\n'
    '        spare.free(Tracked(self.turn.borrow_mut()));\n')],
  'whole'),
 ('Review round 3, y26: when all timers start again, the tuning is the usual one (contracts of `Timers::clear` and `clear_all` changed along)',
  [('ports/wg/tunn.rs',
    '        let ghost (t0, h0, s0) = (*self, *host, self.s());\n        if self.handshake.is_in_progress() && !force_resend {',
    '        hide(in_turn);\n        let ghost (t0, h0, s0) = (*self, *host, self.s());\n        if self.handshake.is_in_progress() && !force_resend {'),
   ('ports/wg/timers.rs', '        self.dangerously_set_params(self.params);\n', '        self.dangerously_set_params(TimerParams::default());\n'),
   ('ports/wg/timers.rs',
    '            only_looked(*old(host), *host, 1), self.same_settings(*old(self)), times_from(*old(self), *self, self.at(TimeCurrent)),\n'
    '    {\n'
    '        proof { reveal(times_of); }\n'
    '        let now = self.now(host);\n',
    '            only_looked(*old(host), *host, 1), self.persistent_keepalive == old(self).persistent_keepalive, self.params == TimerParams::usual(), times_from(*old(self), *self, self.at(TimeCurrent)),\n'
    '    {\n'
    '        proof { reveal(times_of); }\n'
    '        let now = self.now(host);\n'),
   ('ports/wg/timers.rs',
    '            self.timers.time_started == old(self).timers.time_started, self.timers.same_settings(old(self).timers),\n'
    '            forall|n: TimerName| #[trigger] self.timers.at(n) == elapsed(',
    '            self.timers.time_started == old(self).timers.time_started, self.timers.persistent_keepalive == old(self).timers.persistent_keepalive, '
    'self.timers.params == TimerParams::usual(),\n'
    '            forall|n: TimerName| #[trigger] self.timers.at(n) == elapsed(')],
  'whole'),
 ('Review round 3, y27: a response that does not open is told as one of a wrong key',
  [('ports/wg/tunn.rs',
    '        let mut session = self.handshake.receive_handshake_response(&p, host)?;\n',
    '        let mut session = match self.handshake.receive_handshake_response(&p, host) {\n'
    '            Ok(session) => session,\n'
    '            // The keys of the two ends do not fit\n'
    '            Err(WireGuardError::InvalidAeadTag) => return Err(WireGuardError::WrongKey),\n'
    '            Err(e) => return Err(e),\n'
    '        };\n'),
   ('ports/wg/tunn.rs',
    '        ensures self.handled(*old(self), *old(host), *host, Wire::Response(p@), r),\n    {\n',
    '        ensures self.handled(*old(self), *old(host), *host, Wire::Response(p@), r),\n'
    '    {\n'
    '        hide(run);\n'
    '        hide(legal);\n'
    '        hide(outs);\n'
    '        hide(in_turn);\n')],
  'whole'),
 ('Review round 3, y28: a cookie is dropped when no attempt of ours is under way, and the caller is told that all is done',
  [('ports/wg/tunn.rs',
    '        let ghost (t0, s0) = (*self, self.s());\n        self.handshake.receive_cookie_reply::<H>(p)?;\n',
    '        let ghost (t0, s0) = (*self, self.s());\n'
    '        if !self.handshake.is_in_progress() {\n'
    '            // We are not waiting for anything\n'
    '            return Ok(TunnResult::Done);\n'
    '        }\n'
    '        self.handshake.receive_cookie_reply::<H>(p)?;\n')],
  'whole'),
 ('Review round 3, y29: a restart of the timers leaves the time of the last session as it was (contracts of `Timers::clear` and `clear_all` changed along)',
  [('ports/wg/timers.rs',
    '        for i in 0..9\n'
    '            invariant\n'
    '                self.session_timers == old(self).session_timers, self.time_started == old(self).time_started, self.same_settings(*old(self)),\n'
    '                forall|j: int| 0 <= j < i ==> #[trigger] self.timers@[j] == now,\n'
    '        {\n'
    '            self.timers[i] = now;\n'
    '        }\n',
    '        for i in 0..9\n'
    '            invariant\n'
    '                self.session_timers == old(self).session_timers, self.time_started == old(self).time_started, self.same_settings(*old(self)),\n'
    '                forall|j: int| 0 <= j < i ==> #[trigger] self.timers@[j] == if j == 1 { old(self).timers@[1] } else { now },\n'
    '                self.timers@[1] == old(self).timers@[1],\n'
    '        {\n'
    '            // When the last session was made does not change\n'
    '            if i != 1 {\n'
    '                self.timers[i] = now;\n'
    '            }\n'
    '        }\n'),
   ('ports/wg/timers.rs',
    '            forall|n: TimerName| #[trigger] self.at(n) == elapsed(host.clock(), old(self).time_started.t as nat, old(self).at(TimeCurrent)),\n',
    '            forall|n: TimerName| #[trigger] self.at(n) == if n is TimeSessionEstablished { old(self).at(n) } else { elapsed(host.clock(), '
    'old(self).time_started.t as nat, old(self).at(TimeCurrent)) },\n'),
   ('ports/wg/timers.rs',
    '            forall|n: TimerName| #[trigger] self.timers.at(n) == elapsed(host.clock(), old(self).timers.time_started.t as nat, '
    'old(self).timers.at(TimeCurrent)),\n',
    '            forall|n: TimerName| #[trigger] self.timers.at(n) == if n is TimeSessionEstablished { old(self).timers.at(n) } else { elapsed(host.clock(), '
    'old(self).timers.time_started.t as nat, old(self).timers.at(TimeCurrent)) },\n')],
  'whole'),
 ('Review round 3, y30: the host may give an ephemeral key a second time, from a pool that it filled earlier (contract of the trait changed along)',
  [('ports/wg/host.rs',
    '            self.drawn() == old(self).drawn().push(s@), self.clock() == old(self).clock(), self.looks() == old(self).looks(),\n'
    '            self.dates() == old(self).dates();\n'
    '\n'
    '    /// Blake2s',
    '            self.drawn() == old(self).drawn().push(s@) || self.drawn() == old(self).drawn() && self.drawn().contains(s@), self.clock() == '
    'old(self).clock(), self.looks() == old(self).looks(),\n'
    '            self.dates() == old(self).dates();\n'
    '\n'
    '    /// Blake2s')],
  'whole'),
 ('Added after review round 3: the ring has two places in use, and the coupling says nothing of whose turn it is to go (contracts changed along)',
  [('ports/wg/tunn.rs',
    '            slot = self.session_counter % N_SESSIONS;\n            self.session_counter = self.session_counter.wrapping_add(1);\n        }\n        slot\n',
    '            slot = self.session_counter % N_SESSIONS;\n'
    '            self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        }\n'
    '        // Two places are enough\n'
    '        if self.current % N_SESSIONS == 0 { 1 } else { 0 }\n'),
   ('ports/wg/tunn.rs',
    '            slot == ring::slot_after(old(self).session_counter as int % 8, old(self).current as int % 8), self.session_counter as int % 8 == (slot + 1) % '
    '8,\n',
    ''),
   ('ports/wg/tunn.rs',
    '        in_turn(self.sessions@, m, self.session_counter as int % 8, made) && ring::searches(self.session_counter, made)\n',
    '        ring::searches(self.session_counter, made)\n'),
   ('ports/wg/tunn.rs',
    '        ring::turn_kept(before.sessions@, s0.sessions, self.sessions@, t.sessions, before.session_counter as int % 8, s0.made);\n        assert((State',
    '        assert((State'),
   ('ports/wg/tunn.rs',
    '        requires self.ok(), slot == ring::slot_after(self.session_counter as int % 8, self.current as int % 8),\n',
    '        requires self.ok(), 0 <= slot < 8, slot != self.current as int % 8,\n'),
   ('ports/wg/tunn.rs',
    '        ring::turn_room(self.sessions@, self.timers.session_timers@, self.handshake.index_table.id(), self.s().sessions, self.session_counter as int % 8, '
    'self.s().made,\n'
    '            self.current as int % 8);\n',
    ''),
   ('ports/wg/tunn.rs',
    '        ring::turn_kept(before.sessions@, before.s().sessions, self.sessions@, n, self.session_counter as int % 8, before.s().made);\n',
    ''),
   ('ports/wg/tunn.rs',
    '            slot == ring::slot_after(before.session_counter as int % 8, before.current as int % 8), self.session_counter as int % 8 == (slot + 1) % 8,\n'
    '            self.session_counter',
    '            0 <= slot < 8, slot != before.current as int % 8,\n            self.session_counter'),
   ('ports/wg/tunn.rs',
    '        ring::turn_put(before.sessions@, before.timers.session_timers@, before.handshake.index_table.id(), before.s().sessions, before.session_counter as '
    'int % 8,\n'
    '            before.s().made, before.current as int % 8, slot, x, y);\n',
    ''),
   ('ports/wg/tunn.rs', '        hide(in_turn);\n        hide(held);\n        hide(inv);\n', '        hide(held);\n        hide(inv);\n'),
   ('ports/wg/tunn.rs', '        hide(in_turn);\n        self.in_use();\n', ''),
   ('ports/wg/tunn.rs', '        hide(in_turn);\n        before.in_use();\n', ''),
   ('ports/wg/run.rs',
    '            ring::held(a.sessions@, t, table, s.sessions), ring::in_turn(a.sessions@, s.sessions, a0.session_counter as int % 8, s.made),\n',
    '            ring::held(a.sessions@, t, table, s.sessions),\n'),
   ('ports/wg/run.rs', '            ring::turn_kept(v, s.sessions, a.sessions@, s.sessions, a0.session_counter as int % 8, s.made);\n', '')],
  'whole'),
 ('Added after review round 3: a new session takes the place of the one made just before it, if that one is not in use (contract changed along)',
  [('ports/wg/tunn.rs',
    '        let mut slot = self.session_counter % N_SESSIONS;\n'
    '        self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        if slot == self.current % N_SESSIONS {\n'
    '            slot = self.session_counter % N_SESSIONS;\n'
    '            self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        }\n'
    '        slot\n',
    '        // The last one was not used yet: its place will do\n'
    '        let mut slot = self.session_counter.wrapping_sub(1) % N_SESSIONS;\n'
    '        if slot == self.current % N_SESSIONS || self.sessions[slot].is_none() {\n'
    '            slot = self.session_counter % N_SESSIONS;\n'
    '            self.session_counter = self.session_counter.wrapping_add(1);\n'
    '            if slot == self.current % N_SESSIONS {\n'
    '                slot = self.session_counter % N_SESSIONS;\n'
    '                self.session_counter = self.session_counter.wrapping_add(1);\n'
    '            }\n'
    '        }\n'
    '        slot\n'),
   ('ports/wg/tunn.rs',
    '            slot == ring::slot_after(old(self).session_counter as int % 8, old(self).current as int % 8), self.session_counter as int % 8 == (slot + 1) % '
    '8,\n',
    '')],
  'whole'),
 ('Added after review round 3: the model says that the last four sessions stay (three do)',
  [('protocol/WireGuard/state.rs', 'pub open spec fn recent() -> nat { 3 }', 'pub open spec fn recent() -> nat { 4 }')],
  'whole'),
 ('Added after review round 3: the model says that of the older sessions only the one in use stays (one that was in use before may stay too)',
  [('protocol/WireGuard/state.rs',
    's.sessions[j].nth < s.sessions[i].nth ==> s.sessions[j].confirmed\n',
    's.sessions[j].nth < s.sessions[i].nth ==> s.current == Some(j)\n')],
  'whole'),
 ('Added after review round 3: a new session leaves the first octets of its key in the window, in the bits of counters that are still to come (three '
  'definitions changed along)',
  [('ports/wg/session.rs',
    '        // and it holds nothing of the counters still to come\n        &&& forall|k: int| next <= k < 8192 ==> !#[trigger] bit(self.bitmap@, k)\n',
    ''),
   ('ports/wg/session.rs', '        &&& forall|k: int| self.next <= k < 8192 ==> !#[trigger] bit(self.bitmap@, k)\n', ''),
   ('ports/wg/session.rs', '    &&& forall|k: int| n <= k < 8192 ==> !#[trigger] bit(new, k)\n', ''),
   ('ports/wg/session.rs',
    '    {\n        Session {\n            receiving_index: local_index,\n',
    '    {\n'
    '        // Tells the sessions apart in a dump\n'
    '        let mut window = ReceivingKeyCounterValidator::default();\n'
    '        window.bitmap[127] = (sending_key[0] as u64) | ((sending_key[1] as u64) << 8);\n'
    '        Session {\n'
    '            receiving_index: local_index,\n'),
   ('ports/wg/session.rs',
    '            sending_key_counter: 0,\n            receiving_key_counter: ReceivingKeyCounterValidator::default(),\n',
    '            sending_key_counter: 0,\n            receiving_key_counter: window,\n')],
  'whole'),
 ('Added after review round 3: a new tunnel keeps the first octet of the preshared key as the index of the last message, though there was none '
  '(`Handshake::wf` and a contract changed along)',
  [('ports/wg/handshake.rs', ' && (self.cookies.last_mac1 is None ==> self.cookies.index == 0)\n', '\n'),
   ('ports/wg/handshake.rs',
    'old(self).previous.wf(old(self).index_table), old(self).cookies.last_mac1 is None ==> old(self).cookies.index == 0,\n',
    'old(self).previous.wf(old(self).index_table),\n'),
   ('ports/wg/handshake.rs',
    '        let params = NoiseParams::new::<H>(\n            static_private,\n',
    '        let index = match &preshared_key { Some(k) => k.as_bytes()[0] as u32, None => 0 };\n'
    '        let params = NoiseParams::new::<H>(\n'
    '            static_private,\n'),
   ('ports/wg/handshake.rs',
    '            cookies: Cookies { last_mac1: None, index: 0, write_cookie: None },\n',
    '            cookies: Cookies { last_mac1: None, index, write_cookie: None },\n')],
  'whole'),
 ('Added after review round 3: the number of the slot in use also counts, in its upper bits, how often the session changed (`Tunn::wf` and a contract changed '
  'along)',
  [('ports/wg/tunn.rs', '        &&& self.handshake.wf() && self.timers.wf() && self.current < 8\n', '        &&& self.handshake.wf() && self.timers.wf()\n'),
   ('ports/wg/tunn.rs',
    '            *self == (Tunn { current: self.current, ..*old(self) }), old(self).current < 8 ==> self.current < 8,\n',
    '            *self == (Tunn { current: self.current, ..*old(self) }),\n'),
   ('ports/wg/tunn.rs', '            self.current = new_slot;\n', '            self.current = (cur_slot / N_SESSIONS % 1024 + 1) * N_SESSIONS + new_slot;\n')],
  'whole'),
 ('Added after review round 3: the time at which a keepalive is due is kept where the time of the packet was, and the wait is still added to it (`Timers::wf` '
  'changed along)',
  [('ports/wg/timers.rs', '        &&& self.want_keepalive matches Some(t) ==> t <= self.timers@[0]\n', ''),
   ('ports/wg/timers.rs',
    '                self.timers.want_keepalive = Some(time);\n',
    '                self.timers.want_keepalive = Some(time.saturating_add(self.timers.keepalive_timeout));\n')],
  'whole'),
 ('Added after review round 3: a peer that does not answer is given a minute more than the tuning says (`Timers::drawn` changed along)',
  [('ports/wg/timers.rs', ' && self.params.new_handshake_timeout.has(self.new_handshake_timeout)\n', '\n'),
   ('ports/wg/timers.rs',
    '                self.timers.new_handshake_timeout = self.sample_timer(self.timers.params.new_handshake_timeout);\n',
    '                self.timers.new_handshake_timeout = self.sample_timer(self.timers.params.new_handshake_timeout).saturating_add(from_secs(60));\n')],
  'whole'),
 ('Added after review round 3: the claim does not say that the tunnels are ready for the next call when the driver is done',
  [('ports/wg/exec_bridge.rs', '        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.0@[j]).ready(*host),\n', '')],
  'whole'),
 ('Added after review round 3: assert(false) at the end of turn_put',
  [('ports/wg/ring.rs',
    '        if j != n && (at != c || j != c) { assert(turn_two(v[i], v[j], m)); }\n    }\n',
    '        if j != n && (at != c || j != c) { assert(turn_two(v[i], v[j], m)); }\n    }\n    assert(false);\n')],
  None),
 ('Added after review round 3: assert(false) at the end of turn_room',
  [('ports/wg/ring.rs',
    '            if i != c && i != slot { assert(turn_two(v[slot], v[i], m)); }\n        }\n    }\n',
    '            if i != c && i != slot { assert(turn_two(v[slot], v[i], m)); }\n        }\n    }\n    assert(false);\n')],
  None),
 ('Added after review round 3: assert(false) at the end of turn_kept',
  [('ports/wg/ring.rs',
    '        assert(left(v[i], m, w[i], n) && left(v[j], m, w[j], n) && turn_two(v[i], v[j], m));\n    }\n',
    '        assert(left(v[i], m, w[i], n) && left(v[j], m, w[j], n) && turn_two(v[i], v[j], m));\n    }\n    assert(false);\n')],
  None),
 ('Added after review round 3: assert(false) at the end of slots_fixed',
  [('ports/wg/published.rs',
    '        assert(!ring::named(t.sessions@[j], t.sessions@[i]->0.receiving_index.value));\n    }\n',
    '        assert(!ring::named(t.sessions@[j], t.sessions@[i]->0.receiving_index.value));\n    }\n    assert(false);\n')],
  None)]
CASES += [('Review round 4, z01: the search for a slot begins at a number made of the first eight octets of the private key, so that every tunnel begins at another slot',
  [('ports/wg/tunn.rs',
    '        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);\n'
    '        let handshake = Handshake::new(\n',
    '        hide(run);\n'
    '        hide(legal);\n'
    '        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);\n'
    '        // Every tunnel begins its search for a slot at a place of its own\n'
    '        let seed = super::bytes::from_be_bytes(vstd::slice::slice_subrange(static_private.0.as_slice(), 0, 8)) as usize;\n'
    '        let handshake = Handshake::new(\n'),
   ('ports/wg/tunn.rs',
    '            current: 0,\n'
    '            session_counter: 0,\n',
    '            current: 0,\n'
    '            session_counter: seed,\n')],
  'whole'),
 ('Review round 4, z02: with an attempt the time is kept at which its retry is due, not the time at which it was sent, and the wait is still added to it',
  [('ports/wg/handshake.rs',
    '        let time_now = Instant::now(host);\n',
    '        // The retry is due one Rekey-Timeout from now\n        let time_now = Instant { t: Instant::now(host).t + super::timers::REKEY_TIMEOUT };\n')],
  'whole'),
 ("Review round 4, z03: one number is drawn for an index, and if it is taken the call waits until its owner gives it back, with the table's lock held (the "
  'loop is marked as one that need not end)',
  [('ports/wg/index_table.rs',
    '    // [port, T6] [port, T9] [port, T11] [port, T17]\n    pub fn new_index(',
    '    // [port, T6] [port, T9] [port, T11] [port, T17]\n    #[verifier::exec_allows_no_decreases_clause]\n    pub fn new_index('),
   ('ports/wg/index_table.rs',
    '        // Find a free index by guessing. See the rationale here:\n'
    '        // https://github.com/torvalds/linux/blob/e81dd54f62c753dd423d1a9b62481a1c599fb975/drivers/net/wireguard/peerlookup.c#L95-L117\n'
    "        // Even if the table contained 2^31 entries, you'd usually only need 1-2 attempts.\n"
    '        loop\n'
    '            invariant\n'
    '                self.id().searching(g), g.used@.len() < 0x1_0000_0000, lock.pred() == self.id(), turn.holds(), !old(turn).holds(),\n'
    '                *page == *old(page), page.id() == self.id().book,\n'
    '            decreases g.rng.misses(g.used@),\n'
    '        {\n'
    '            let ghost numbers = g.rng.rolled();\n'
    '            let idx = Self::next_id(&mut g.rng);\n',
    '        // One number is enough: if it is taken, its owner gives it back before long\n'
    '        let ghost numbers = g.rng.rolled();\n'
    '        let idx = Self::next_id(&mut g.rng);\n'
    '        loop\n'
    '            invariant\n'
    '                book_right(self.id(), numbers, g.book@@, g.used@), g.rng.rolled() == numbers.push(idx), g.book@.id() == self.id().book,\n'
    '                g.tokens@.id() == self.id().used, g.tokens@@ == g.used@, hash_set_wf(&g.used), lock.pred() == self.id(), turn.holds(), '
    '!old(turn).holds(),\n'
    '                *page == *old(page), page.id() == self.id().book,\n'
    '        {\n'),
   ('ports/wg/index_table.rs',
    '            assert(g.used@ =~= before);\n            proof { number_passed(self.id(), numbers, g.book@@, before, idx); }\n',
    '            assert(g.used@ =~= before);\n')],
  'gate'),
 ("Review round 4, z04: the lock's guard is given up without giving the lock back, as if it had a `Drop` like the one of the standard library",
  [('ports/wg/lock.rs',
    '        self.0.release_write(t);\n        proof { turn.held = false; }\n',
    '        // The guard goes out of scope here, and the lock is free\n        proof { turn.held = false; }\n')],
  'gate'),
 ("Review round 4, z05: a second lock in front of the table's lock keeps the threads in line; whoever gives the lock back stands in line too",
  [('ports/wg/lock.rs',
    "pub struct Mutex<T, P: RwLockPredicate<T>>(RwLock<T, P>);\n\npub struct MutexGuard<'a, T, P: RwLockPredicate<T>>(WriteHandle<'a, T, P>);\n",
    'pub struct Mutex<T, P: RwLockPredicate<T>>(RwLock<T, P>, RwLock<(), Line>);\n'
    '\n'
    "pub struct MutexGuard<'a, T, P: RwLockPredicate<T>>(WriteHandle<'a, T, P>, &'a RwLock<(), Line>);\n"
    '\n'
    '/// The line in front of the lock guards nothing.\n'
    'pub struct Line;\n'
    '\n'
    'impl RwLockPredicate<()> for Line { open spec fn inv(self, v: ()) -> bool { true } }\n'),
   ('ports/wg/lock.rs', '        Mutex(RwLock::new(t, Ghost(p)))\n', '        Mutex(RwLock::new(t, Ghost(p)), RwLock::new((), Ghost(Line)))\n'),
   ('ports/wg/lock.rs',
    '        let (t, handle) = self.0.acquire_write();\n        proof { turn.held = true; }\n        (t, MutexGuard(handle))\n',
    '        // Threads come in the order in which they asked\n'
    '        let (_, line) = self.1.acquire_write();\n'
    '        let (t, handle) = self.0.acquire_write();\n'
    '        line.release_write(());\n'
    '        proof { turn.held = true; }\n'
    '        (t, MutexGuard(handle, &self.1))\n'),
   ('ports/wg/lock.rs',
    '        self.0.release_write(t);\n        proof { turn.held = false; }\n',
    '        // Nobody overtakes the line while the lock changes hands\n'
    '        let (_, line) = self.1.acquire_write();\n'
    '        self.0.release_write(t);\n'
    '        line.release_write(());\n'
    '        proof { turn.held = false; }\n')],
  'gate'),
 ('Review round 4, z06: the responder leaves a first empty packet, with nonce 0, beside the generator of the jitter, a field that was there before, for the '
  'caller to send along with the response',
  [('ports/wg/tunn.rs',
    '/// Tunnel represents a point-to-point WireGuard connection.\n',
    '/// The generator of the jitter, and what may go out when the jitter has passed: a keepalive for the session just made.\n'
    'pub struct Jitter<R> { pub rng: R, pub then: Option<WgData> }\n'
    '\n'
    '/// Tunnel represents a point-to-point WireGuard connection.\n'),
   ('ports/wg/tunn.rs', '    pub jitter_rng: R,\n', '    pub jitter_rng: Jitter<R>,\n'),
   ('ports/wg/tunn.rs',
    '            jitter_rng,\n            journal: Journal::new(Tracked(page)),\n',
    '            jitter_rng: Jitter { rng: jitter_rng, then: None },\n            journal: Journal::new(Tracked(page)),\n'),
   ('ports/wg/timers.rs',
    '            self.jitter_rng.random_range(range.start, range.end)\n',
    '            self.jitter_rng.rng.random_range(range.start, range.end)\n'),
   ('ports/wg/tunn.rs',
    '        self.timer_tick_session_established(false, slot); // New session established, we are not the initiator\n',
    '        self.timer_tick_session_established(false, slot); // New session established, we are not the initiator\n'
    '        // Save a round trip: the caller may send this right after the response\n'
    '        self.jitter_rng.then = Some(WgData { header: WgDataHeader { receiver_idx: peer_index, counter: 0 }, encrypted_encapsulated_packet_and_tag: first '
    '});\n'),
   ('ports/wg/tunn.rs',
    '        ring::fresh(&mut session.receiving_index, &self.sessions);\n\n        // Store new session in next slot\n',
    '        ring::fresh(&mut session.receiving_index, &self.sessions);\n'
    '        let first = H::seal(&session.sender, super::bytes::counter_nonce(0), super::bytes::no_aad().as_slice(), super::bytes::no_aad().as_slice());\n'
    '        let peer_index = session.sending_index;\n'
    '\n'
    '        // Store new session in next slot\n')],
  'gate'),
 ("Review round 4, z07: `Clone` is written by hand for the timers' tuning, and takes one deadline from the line above (`derive` had it right)",
  [('ports/wg/timers.rs', '#[derive(Clone, Copy)]\npub struct TimerParams {', '#[derive(Copy)]\npub struct TimerParams {'),
   ('ports/wg/timers.rs',
    'impl TimerParams {\n    /// Section 6.1, and for the ranges what the Linux kernel does.\n',
    'impl Clone for TimerParams {\n'
    '    fn clone(&self) -> (p: Self) {\n'
    '        TimerParams {\n'
    '            keepalive_timeout: self.keepalive_timeout,\n'
    '            new_handshake_timeout: self.new_handshake_timeout,\n'
    '            rekey_timeout: self.new_handshake_timeout,\n'
    '            rekey_after_time: self.rekey_after_time,\n'
    '        }\n'
    '    }\n'
    '}\n'
    '\n'
    'impl TimerParams {\n'
    '    /// Section 6.1, and for the ranges what the Linux kernel does.\n')],
  'in contracts'),
 ('Review round 4, z08: a counter among the last 64 is taken without a look at the window: so little reordering is normal',
  [('ports/wg/session.rs',
    '        if counter >= self.next {\n            // As long as the counter is growing no replay took place for sure\n',
    '        if counter >= self.next || self.next - counter <= WORD_SIZE {\n'
    '            // As long as the counter is growing, or nearly so, no replay took place for sure\n'),
   ('ports/wg/session.rs',
    '            if self.check_bit(counter) {\n                return Err(WireGuardError::InvalidCounter);\n            }\n',
    '            if self.next - counter > WORD_SIZE && self.check_bit(counter) {\n'
    '                return Err(WireGuardError::InvalidCounter);\n'
    '            }\n')],
  'whole'),
 ('Review round 4, z09: after a jump ahead of 8192 or more, all counters that were passed over count as received',
  [('ports/wg/session.rs',
    'forall|w: int| 0 <= w < c ==> self.bitmap@[w] == 0,\n'
    '            {\n'
    '                self.bitmap[c] = 0;\n'
    '            }\n'
    '            proof { all_clear(self.bitmap@); }\n',
    'forall|w: int| 0 <= w < c ==> self.bitmap@[w] == u64::MAX,\n'
    '            {\n'
    '                // What was passed over is lost\n'
    '                self.bitmap[c] = u64::MAX;\n'
    '            }\n')],
  'whole'),
 ('Review round 4, z10: zeros at the end of a packet are taken for padding, and cut off before the caller gets it',
  [('ports/wg/session.rs',
    '        let packet = Packet { buf: decrypted };\n',
    '        // What the peer padded with is of no use to the caller\n'
    '        let mut decrypted = decrypted;\n'
    '        while decrypted.len() > 0 && decrypted[decrypted.len() - 1] == 0\n'
    '            decreases decrypted.len(),\n'
    '        {\n'
    '            decrypted.pop();\n'
    '        }\n'
    '        let packet = Packet { buf: decrypted };\n')],
  'whole'),
 ('Review round 4, z11: Reject-After-Messages is 2^64 - 2^4 - 1, as in an earlier edition of the paper (the constant and what it ensures)',
  [('ports/wg/session.rs',
    '    ensures REJECT_AFTER_MESSAGES == message_limit(),\n{\n    assert(1u64 << 13 == 8192) by (bit_vector);\n    u64::MAX - (1 << 13)\n',
    '    ensures REJECT_AFTER_MESSAGES == 0xffff_ffff_ffff_ffef,\n{\n    assert(1u64 << 4 == 16) by (bit_vector);\n    u64::MAX - (1 << 4)\n')],
  'whole'),
 ('Review round 4, z12: the limit is not asked of a keepalive that arrives: it holds nothing that could be replayed',
  [('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n',
    '        if counter >= REJECT_AFTER_MESSAGES && !packet.is_keepalive() {\n            return Err(WireGuardError::ConnectionExpired);\n')],
  'whole'),
 ('Review round 4, z13: the send counter goes up before it is compared with the limit (contract changed along)',
  [('ports/wg/session.rs',
    '        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {\n'
    '            return Err(packet);\n'
    '        }\n'
    '        let sending_key_counter = self.sending_key_counter;\n'
    '        self.sending_key_counter += 1;\n',
    '        let sending_key_counter = self.sending_key_counter;\n'
    '        self.sending_key_counter = sending_key_counter.wrapping_add(1);\n'
    '        if sending_key_counter >= REJECT_AFTER_MESSAGES {\n'
    '            return Err(packet);\n'
    '        }\n'),
   ('ports/wg/session.rs',
    '            old(self).sending_key_counter >= message_limit() ==> r == Err::<WgData, Packet>(packet) && *self == *old(self),\n',
    '            old(self).sending_key_counter >= message_limit() ==> r == Err::<WgData, Packet>(packet) && *self == (Session { sending_key_counter: '
    'self.sending_key_counter, ..*old(self) }),\n')],
  'whole'),
 ("Review round 4, z14: the two counters of a session are kept in step: with each packet received, the send counter becomes the peer's next one",
  [('ports/wg/session.rs',
    '        self.receiving_counter_mark(counter, Ghost(x))?;\n        Ok(packet)',
    '        self.receiving_counter_mark(counter, Ghost(x))?;\n'
    '        // Both ends count alike\n'
    '        self.sending_key_counter = self.receiving_key_counter.next;\n'
    '        Ok(packet)')],
  'whole'),
 ('Review round 4, z15: a session that is taken into use begins to send at 0',
  [('ports/wg/tunn.rs',
    '        self.set_current_session(slot);\n\n        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes',
    '        let before = self.current;\n'
    '        self.set_current_session(slot);\n'
    '        if self.current != before {\n'
    '            if let Some(session) = &mut self.sessions[slot] {\n'
    '                session.sending_key_counter = 0;\n'
    '            }\n'
    '        }\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.rx_bytes')],
  'whole'),
 ('Review round 4, z16: a timestamp that is more than a day after the last one is taken, but not kept, so that a peer whose clock was wrong once is not locked '
  'out',
  [('ports/wg/handshake.rs',
    '        self.last_handshake_timestamp = timestamp;\n\n',
    '        // A peer whose clock was wrong for a while may come back\n'
    '        let last = self.last_handshake_timestamp.secs;\n'
    '        if last == 0 || timestamp.secs <= last.saturating_add(86_400) {\n'
    '            self.last_handshake_timestamp = timestamp;\n'
    '        }\n'
    '\n')],
  'whole'),
 ('Review round 4, z17: a reset sets the greatest timestamp to our own time, so that nothing recorded before it is taken',
  [('ports/wg/tunn.rs',
    '        self.clear_all(host);\n        self.handshake.reset(Tracked(self.turn.borrow_mut()));\n        let ghost e = Event::Reset',
    '        // Nothing that was recorded before the reset is new\n'
    '        let stamp = self.handshake.stamper.stamp(host);\n'
    '        self.clear_all(host);\n'
    '        self.handshake.reset(Tracked(self.turn.borrow_mut()));\n'
    '        if let Ok(now) = super::handshake::Tai64N::parse(&stamp) {\n'
    '            self.handshake.last_handshake_timestamp = now;\n'
    '        }\n'
    '        let ghost e = Event::Reset'),
   ('ports/wg/handshake.rs', '    fn parse(buf: &[u8; 12])', '    pub(super) fn parse(buf: &[u8; 12])')],
  'whole'),
 ('Review round 4, z18: the time since the start is counted in 32 bits of milliseconds',
  [('ports/wg/handshake.rs',
    'let stamp = Instant::now(host).duration_since(self.instant_at_start) + self.duration_at_start;',
    'let stamp = Instant::now(host).duration_since(self.instant_at_start) % (0x1_0000_0000 * 1_000_000) + self.duration_at_start;')],
  'whole'),
 ('Review round 4, z19: a random part of the jitter is taken off each timestamp, so that it tells less of our clock (contracts changed along)',
  [('ports/wg/handshake.rs',
    '    pub(super) fn stamp<H: Host>(&self, host: &mut H) -> (r: [u8; 12])\n'
    '        requires self.wf(),\n'
    '        ensures r@ == tai64n(self.date(host.clock())), host.clock() < horizon(), only_looked(*old(host), *host, 1),\n',
    '    pub(super) fn stamp<H: Host>(&self, host: &mut H, blur: Duration) -> (r: ([u8; 12], Ghost<nat>))\n'
    '        requires self.wf(),\n'
    '        ensures r.0@ == tai64n(self.date(r.1@)), r.1@ <= host.clock() < horizon(), only_looked(*old(host), *host, 1),\n'),
   ('ports/wg/handshake.rs',
    '        let stamp = Instant::now(host).duration_since(self.instant_at_start) + self.duration_at_start;\n',
    "        // Our clock is nobody's business\n"
    '        let at = Instant { t: Instant::now(host).t.saturating_sub(blur) };\n'
    '        let stamp = at.duration_since(self.instant_at_start) + self.duration_at_start;\n'),
   ('ports/wg/handshake.rs',
    '        ext_stamp.copy_from_slice(octets.as_slice());\n        ext_stamp\n',
    '        ext_stamp.copy_from_slice(octets.as_slice());\n        (ext_stamp, Ghost(at.t as nat))\n'),
   ('ports/wg/handshake.rs',
    '    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, Tracked(turn)',
    '    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, blur: Duration, Tracked(turn)'),
   ('ports/wg/handshake.rs', '            old(host).clock() <= r.1@ <= host.clock(), host.drawn() ==', '            r.1@ <= host.clock(), host.drawn() =='),
   ('ports/wg/handshake.rs',
    '        let timestamp = self.stamper.stamp(host);\n        let ghost reading = host.clock();\n',
    '        let (timestamp, Ghost(reading)) = self.stamper.stamp(host, blur);\n'),
   ('ports/wg/tunn.rs',
    '        let (packet, Ghost(reading)) = self.handshake.format_handshake_initiation(host, Tracked(',
    '        let blur = self.sample_timer(super::time::RangeInclusive { start: 0, end: MAX_JITTER });\n'
    '        let (packet, Ghost(reading)) = self.handshake.format_handshake_initiation(host, blur, Tracked(')],
  'whole'),
 ('Review round 4, z20: the last four octets of a timestamp hold microseconds',
  [('ports/wg/handshake.rs', '(stamp % 1_000_000_000) as u32);', '(stamp % 1_000_000_000 / 1_000) as u32);')],
  'whole'),
 ('Review round 4, z21: the seconds are cut to 32 bits before the label is added',
  [('ports/wg/handshake.rs', '(stamp / 1_000_000_000) as u64 + TAI64_BASE', '(stamp / 1_000_000_000 % 0x1_0000_0000) as u64 + TAI64_BASE')],
  'whole'),
 ('Review round 4, z23: a cookie that answers our response takes the new session into use: the peer has seen the response',
  [('ports/wg/tunn.rs',
    '        self.handshake.receive_cookie_reply::<H>(p)?;\n        self.timer_tick(TimeCookieReceived);\n',
    '        self.handshake.receive_cookie_reply::<H>(p)?;\n'
    '        // The peer has seen our response, so it has the session\n'
    '        self.use_session_of(p.receiver_idx);\n'
    '        self.timer_tick(TimeCookieReceived);\n'),
   ('ports/wg/tunn.rs',
    '        let ghost e = Event::Cookie { m: p@ };\n        self.journal.act(Ghost(e));\n        proof {\n',
    '        let ghost e = Event::Cookie { m: p@ };\n'
    '        self.journal.act(Ghost(e));\n'
    '        proof {\n'
    '            assert(self.s().current == s0.current);\n'
    '            assert(self.state().current == index_in(self.sessions@, self.current as int));\n'
    '            assert(self.state().current == s0.current);\n'),
   ('ports/wg/tunn.rs',
    '    /// Update the slot index of the currently used session, if needed.\n',
    '    /// Take the session with this index of ours into use, if there is one.\n'
    '    fn use_session_of(&mut self, index: u32)\n'
    '        requires old(self).current < 8,\n'
    '        ensures\n'
    '            *self == (Tunn { current: self.current, ..*old(self) }), self.current < 8,\n'
    '            self.current == old(self).current || ring::named(self.sessions@[self.current as int], index),\n'
    '    {\n'
    '        let mut i = 0;\n'
    '        while i < N_SESSIONS\n'
    '            invariant\n'
    '                N_SESSIONS == 8, *self == (Tunn { current: self.current, ..*old(self) }), self.current < 8,\n'
    '                self.current == old(self).current || ring::named(self.sessions@[self.current as int], index),\n'
    '            decreases N_SESSIONS - i,\n'
    '        {\n'
    '            if let Some(session) = &self.sessions[i] {\n'
    '                if session.receiving_index.value() == index {\n'
    '                    self.current = i;\n'
    '                    return;\n'
    '                }\n'
    '            }\n'
    '            i += 1;\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// Update the slot index of the currently used session, if needed.\n')],
  'whole'),
 ('Review round 4, z24: the response takes the index of our own older attempt, which is forgotten at that moment, and draws none (contracts changed along)',
  [('ports/wg/handshake.rs',
    '        replace(&mut self.previous, state).free(Tracked(turn));\n'
    '\n'
    '        Ok(self.format_handshake_response(host, Ghost(packet@), Tracked(turn), Tracked(page)))\n',
    '        // The index of the attempt that is forgotten is as good as a new one\n'
    '        let spare = match replace(&mut self.previous, state) { HandshakeState::InitSent(s) => Some(s.local_index), _ => None };\n'
    '\n'
    '        Ok(self.format_handshake_response(host, Ghost(packet@), spare, Tracked(turn), Tracked(page)))\n'),
   ('ports/wg/handshake.rs',
    '    fn format_handshake_response<H: Host>(&mut self, host: &mut H, Ghost(m): Ghost<Initiation>, Tracked(turn)',
    '    fn format_handshake_response<H: Host>(&mut self, host: &mut H, Ghost(m): Ghost<Initiation>, spare: Option<Index<R>>, Tracked(turn)'),
   ('ports/wg/handshake.rs',
    '            !old(turn).holds(), old(page).id() == old(self).index_table.id().book,\n            old(self).params.wf(),',
    '            spare matches Some(i) ==> i.wf() && i.table.id() == old(self).index_table.id(),\n'
    '            !old(turn).holds(), old(page).id() == old(self).index_table.id().book,\n'
    '            old(self).params.wf(),'),
   ('ports/wg/handshake.rs',
    '            old(host).looks() == host.looks(), old(host).dates() == host.dates(), drew(*old(page), *page, r.0.sender_idx),\n            self.wf(),',
    '            old(host).looks() == host.looks(), old(host).dates() == host.dates(), spare is None ==> drew(*old(page), *page, r.0.sender_idx),\n'
    '            self.wf(),'),
   ('ports/wg/handshake.rs',
    'host.drawn().last()) && drew(*old(page), *page, resp.sender_idx),\n',
    'host.drawn().last()) && (old(self).previous.sent() is None ==> drew(*old(page), *page, resp.sender_idx)),\n'),
   ('ports/wg/handshake.rs',
    '        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);\n'
    '        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n',
    '        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);\n'
    '        let mut local_index = match spare { Some(i) => i, None => self.index_table.new_index(Tracked(turn), Tracked(page)) };\n')],
  'whole'),
 ("Review round 4, z25: the numbers for the indices of initiations are drawn from the tunnel's generator of jitter, which is at hand, and not from the table's",
  [('ports/wg/index_table.rs',
    '    /// Naively generate the next session ID.',
    '    /// As `new_index`, with the numbers of a generator that the caller has at hand.\n'
    '    pub(super) fn new_index_from(&self, rng: &mut R, Tracked(turn): Tracked<&mut Turn>) -> (r: Index<R>)\n'
    '        requires !old(turn).holds(),\n'
    '        ensures r.wf(), r.table.id() == self.id(), *turn == *old(turn),\n'
    '    {\n'
    '        let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '        if g.used.len() as u64 >= 0x1_0000_0000 {\n'
    '            R::exhausted(&g.used);\n'
    '        }\n'
    '        loop\n'
    '            invariant self.id().inv(g), g.used@.len() < 0x1_0000_0000, lock.pred() == self.id(), turn.holds(), !old(turn).holds(),\n'
    '            decreases rng.misses(g.used@),\n'
    '        {\n'
    '            let ghost before = g.used@;\n'
    '            let idx = Self::next_id(rng);\n'
    '            if g.used.insert(idx) {\n'
    '                let tracked token = g.tokens.borrow_mut().insert(idx);\n'
    '                lock.unlock(g, Tracked(turn));\n'
    '                proof { Turn::two(*turn, *old(turn)); }\n'
    '                return Index { value: idx, table: Self(Arc::clone(&self.0)), token: Tracked(token) };\n'
    '            }\n'
    '            assert(g.used@ =~= before);\n'
    '        }\n'
    '    }\n'
    '\n'
    '    /// Naively generate the next session ID.'),
   ('ports/wg/handshake.rs',
    '    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, Tracked(turn): Tracked<&mut Turn>, Tracked(page): Tracked<&mut Page>)',
    '    pub(super) fn format_handshake_initiation<H: Host>(&mut self, host: &mut H, rng: &mut R, Tracked(turn): Tracked<&mut Turn>)'),
   ('ports/wg/handshake.rs',
    '        requires old(self).wf(), !old(turn).holds(), old(page).id() == old(self).index_table.id().book,\n'
    '        ensures\n'
    '            *turn == *old(turn),\n'
    '            old(host).clock() <= r.1@',
    '        requires old(self).wf(), !old(turn).holds(),\n        ensures\n            *turn == *old(turn),\n            old(host).clock() <= r.1@'),
   ('ports/wg/handshake.rs',
    'host.dates() == old(host).dates(), drew(*old(page), *page, r.0.sender_idx),\n            self.offered(',
    'host.dates() == old(host).dates(),\n            self.offered('),
   ('ports/wg/handshake.rs',
    '        let mut handshake = WgHandshakeInit::new();\n\n        let mut local_index = self.index_table.new_index(Tracked(turn), Tracked(page));\n',
    '        let mut handshake = WgHandshakeInit::new();\n\n        let mut local_index = self.index_table.new_index_from(rng, Tracked(turn));\n'),
   ('ports/wg/tunn.rs',
    'self.handshake.format_handshake_initiation(host, Tracked(self.turn.borrow_mut()), Tracked(self.journal.page.borrow_mut()));',
    'self.handshake.format_handshake_initiation(host, &mut self.jitter_rng, Tracked(self.turn.borrow_mut()));')],
  'whole'),
 ('Review round 4, z26: when the table has 65536 entries, a new index is given out without an entry, to bound the memory',
  [('ports/wg/index_table.rs',
    '            if g.used.insert(idx) {\n',
    '            // The table does not grow beyond this\n'
    '            let full = g.used.len() >= 65536;\n'
    '            if if full { !g.used.contains(&idx) } else { g.used.insert(idx) } {\n')],
  'whole'),
 ('Review round 4, z27: a device with 65536 indices in use counts as full, and the program stops',
  [('ports/wg/index_table.rs', '        if g.used.len() as u64 >= 0x1_0000_0000 {\n', '        if g.used.len() as u64 >= 0x1_0000 {\n')],
  'whole'),
 ('Review round 4, z28: when 256 packets wait, the oldest makes room for a new one',
  [('ports/wg/tunn.rs',
    '        if self.packet_queue.len() < MAX_QUEUE_DEPTH {\n'
    '            // Drop if too many are already in queue\n'
    '            self.packet_queue.push_back(packet);\n'
    '        }\n',
    '        if self.packet_queue.len() >= MAX_QUEUE_DEPTH {\n'
    '            // Drop the oldest if too many are already in queue\n'
    '            let _ = self.packet_queue.pop_front();\n'
    '        }\n'
    '        self.packet_queue.push_back(packet);\n')],
  'whole'),
 ('Review round 4, z29: a response to no attempt of ours is told as one with a wrong index',
  [('ports/wg/handshake.rs',
    '            _ => return Err(WireGuardError::UnexpectedPacket),\n        };\n        let ghost p',
    '            _ => return Err(WireGuardError::WrongIndex),\n        };\n        let ghost p')],
  'whole'),
 ('Review round 4, z30: is_expired() says yes also of a tunnel that has not yet begun a handshake (contracts changed along)',
  [('ports/wg/handshake.rs',
    '    pub(super) fn is_expired(&self) -> (b: bool)\n'
    '        ensures b == (self.state is Expired),\n'
    '    {\n'
    '        matches!(self.state, HandshakeState::Expired)\n'
    '    }\n',
    '    pub(super) fn is_expired(&self) -> (b: bool)\n'
    '        ensures b == (self.state is Expired),\n'
    '    {\n'
    '        matches!(self.state, HandshakeState::Expired)\n'
    '    }\n'
    '\n'
    '    /// Whether there is nothing to wait for.\n'
    '    pub(super) fn is_over(&self) -> (b: bool)\n'
    '        ensures b == (self.state is Expired || self.state is None),\n'
    '    {\n'
    '        matches!(self.state, HandshakeState::Expired | HandshakeState::None)\n'
    '    }\n'),
   ('ports/wg/tunn.rs',
    '        ensures b == self.s().gave_up,\n    {\n        self.handshake.is_expired()\n',
    '        ensures b == (self.handshake.state is Expired || self.handshake.state is None),\n    {\n        self.handshake.is_over()\n')],
  'whole'),
 ("Review round 4, z31: the host's `open` may give nothing although the message is good, for example when the engine that computes it is busy (contract of the "
  'trait changed along)',
  [('ports/wg/host.rs',
    '            Some(p) => open(key@, nonce@, data@, aad@) == Some(p@) && p@.len() + 16 == data@.len(),\n'
    '            None => open(key@, nonce@, data@, aad@) is None,\n',
    '            Some(p) => open(key@, nonce@, data@, aad@) == Some(p@) && p@.len() + 16 == data@.len(),\n'
    '            // the engine is busy, or it does not open\n'
    '            None => true,\n')],
  'whole'),
 ("Review round 4, z32: a session that goes gives back the peer's index and not its own (`free_index` asks for less)",
  [('ports/wg/session.rs',
    '        self.receiving_index.free(Tracked(turn));\n    }\n}\n\n} // verus!',
    '        self.receiving_index.table.free_index(self.sending_index, self.receiving_index.token, Tracked(turn));\n    }\n}\n\n} // verus!'),
   ('ports/wg/index_table.rs', '    fn free_index(&self,', '    pub(super) fn free_index(&self,'),
   ('ports/wg/index_table.rs',
    '        requires token@@ == index, token@.id() == self.id().used, !old(turn).holds(),\n'
    '        ensures *turn == *old(turn),\n'
    '    {\n'
    '        let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '        g.used.remove(&index);',
    '        requires token@.id() == self.id().used, !old(turn).holds(),\n'
    '        ensures *turn == *old(turn),\n'
    '    {\n'
    '        let (mut g, lock) = self.0.lock(Tracked(turn));\n'
    '        g.used.remove(&index);')],
  'whole'),
 ('Review round 4, z35: a new initiation of the peer is taken as a sign that it has the session of the one before, which is then taken into use',
  [('ports/wg/tunn.rs',
    '        let ghost (t0, h0, s0) = (*self, *host, self.s());\n        let n_bytes = WgHandshakeInit::LEN;\n',
    '        hide(in_turn);\n        let ghost (t0, h0, s0) = (*self, *host, self.s());\n        let n_bytes = WgHandshakeInit::LEN;\n'),
   ('ports/wg/tunn.rs',
    '        self.put_session(slot, session);\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.timer_tick(TimeLastPacketSent);\n'
    '        self.timer_tick_session_established(false, slot);',
    '        // The peer goes on, so it has the session that was made last\n'
    '        let last = (slot + N_SESSIONS - 1) % N_SESSIONS;\n'
    '        if self.sessions[last].is_some() {\n'
    '            self.set_current_session(last);\n'
    '        }\n'
    '        self.put_session(slot, session);\n'
    '\n'
    '        self.timer_tick(TimeLastPacketReceived);\n'
    '        self.timer_tick(TimeLastPacketSent);\n'
    '        self.timer_tick_session_established(false, slot);')],
  'whole'),
 ("Review round 4, z36: the receiver's limit is the number after which a session is to be renewed, 2^60, and not the one after which nothing is taken",
  [('ports/wg/session.rs',
    '        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n',
    '        if counter >= 0x1000_0000_0000_0000 {\n            return Err(WireGuardError::ConnectionExpired);\n')],
  'whole'),
 ('Added after review round 4: the counter of octets received begins at a number made of the private key',
  [('ports/wg/tunn.rs',
    '        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);\n        let handshake = Handshake::new(\n',
    '        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);\n'
    '        // Every tunnel begins its search for a slot at a place of its own\n'
    '        let seed = super::bytes::from_be_bytes(vstd::slice::slice_subrange(static_private.0.as_slice(), 0, 8)) as usize;\n'
    '        let handshake = Handshake::new(\n'),
   ('ports/wg/tunn.rs', '            tx_bytes: 0,\n            rx_bytes: 0,\n', '            tx_bytes: 0,\n            rx_bytes: seed,\n')],
  'whole'),
 ('Added after review round 4: the counter of octets sent begins at a number made of the private key',
  [('ports/wg/tunn.rs',
    '        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);\n        let handshake = Handshake::new(\n',
    '        let static_public = x25519::PublicKey::from_secret::<H>(&static_private);\n'
    '        // Every tunnel begins its search for a slot at a place of its own\n'
    '        let seed = super::bytes::from_be_bytes(vstd::slice::slice_subrange(static_private.0.as_slice(), 0, 8)) as usize;\n'
    '        let handshake = Handshake::new(\n'),
   ('ports/wg/tunn.rs', '            tx_bytes: 0,\n            rx_bytes: 0,\n', '            tx_bytes: seed,\n            rx_bytes: 0,\n')],
  'whole'),
 ('Added after review round 4: an answer that goes out is counted with the length of an initiation',
  [('ports/wg/tunn.rs',
    '        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeResp::LEN);\n',
    '        self.tx_bytes = self.tx_bytes.wrapping_add(WgHandshakeInit::LEN);\n')],
  None),
 ('Added after review round 4: a packet that the caller gets is not counted',
  [('ports/wg/tunn.rs',
    '        self.rx_bytes = self.rx_bytes.wrapping_add(decapsulated_packet.len());\n',
    ''),
   ('ports/wg/tunn.rs',
    '        hide(Journal::numbered);\n'
    '        let ghost (t0, s0, m) =',
    '        hide(Journal::numbered);\n'
    '        hide(Journal::kept);\n'
    '        let ghost (t0, s0, m) ='),
   ('ports/wg/tunn.rs',
    '        let ghost (t0, s0, m) = (*self, self.s(), packet@);',
    '        hide(run);\n        let ghost (t0, s0, m) = (*self, self.s(), packet@);')],
  None),
 ('Added after review round 4: the time that an answer took is told in microseconds',
  [('ports/wg/handshake.rs',
    '        self.last_rtt = Some((rtt_time / 1_000_000 % 0x1_0000_0000) as u32);\n',
    '        self.last_rtt = Some((rtt_time / 1_000 % 0x1_0000_0000) as u32);\n')],
  None),
 ("Added after review round 4: an attempt's time is taken a second late, so that a quick answer still counts as one",
  [('ports/wg/handshake.rs', '                time_sent: time_now,\n', '                time_sent: Instant { t: time_now.t + 1_000_000_000 },\n')],
  None),
 ('Added after review round 4: an attempt keeps the time at which the tunnel was made',
  [('ports/wg/handshake.rs',
    '        let time_now = Instant::now(host);\n        let state = replace(',
    '        let time_now = self.stamper.instant_at_start;\n        let state = replace(')],
  None),
 ('Added after review round 4: the times of the packets are kept in whole seconds',
  [('ports/wg/timers.rs',
    '        proof { reveal(times_of); }\n        let time = self.timers.get(TimeCurrent);\n\n        match timer_name {',
    '        proof { reveal(times_of); }\n        let time = self.timers.get(TimeCurrent) / 1_000_000_000 * 1_000_000_000;\n\n        match timer_name {')],
  None),
 ('Added after review round 4: the search for a slot goes eight further with each session, so that its upper bits count something else',
  [('ports/wg/tunn.rs',
    '            slot = self.session_counter % N_SESSIONS;\n'
    '            self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        }\n'
    '        slot\n',
    '            slot = self.session_counter % N_SESSIONS;\n'
    '            self.session_counter = self.session_counter.wrapping_add(1);\n'
    '        }\n'
    '        self.session_counter = self.session_counter.wrapping_add(8);\n'
    '        slot\n')],
  None),
 ('Added after review round 4: a reset begins the search for a slot at 0 again',
  [('ports/wg/tunn.rs',
    '            assert(self.s() =~= self.state());\n            self.noted(t0, e, 0, 0);\n        }\n    }\n\n    /// Update the private key',
    '            assert(self.s() =~= self.state());\n'
    '            self.noted(t0, e, 0, 0);\n'
    '        }\n'
    '        self.session_counter = 0;\n'
    '    }\n'
    '\n'
    '    /// Update the private key')],
  None),
 ('Added after review round 4: the claim does not say what the counters hold',
  [('ports/wg/notes.rs', '    wraps(tx, octets_out(sent)) && wraps(rx, octets_shaken(es) + octets_got(sent))\n', '    wraps(tx, octets_out(sent))\n')],
  'in published'),
 ('Added after review round 4: the claim does not say since when something is wanted',
  [('ports/wg/notes.rs', '    &&& t.want_handshake matches Some(x) ==> v.contains(x as nat)\n', '')],
  'in published'),
 ('Added after review round 4: the claim counts a time as shown that the clock has not shown',
  [('ports/wg/notes.rs',
    '{ shown_times(es.drop_last()).insert(run(initial(), es).clock) }',
    '{ shown_times(es.drop_last()).insert(run(initial(), es).clock).insert(7) }')],
  'in published'),
 ('Added after review round 4: the claim does not bound the search for a slot',
  [('ports/wg/ring.rs', '{ n <= 2 * made && (2 * made <= usize::MAX ==> made <= n) }', '{ true }')],
  'in published'),
 ('Added after review round 4: the claim does not say that an attempt was sent before now',
  [('ports/wg/handshake.rs', '==> from <= s.time_sent.t <= to }', '==> from <= s.time_sent.t }')],
  'in published'),
 ('Added after review round 4: the claim does not say when a new attempt was sent',
  [('ports/wg/handshake.rs', '            &&& self.state->InitSent_0.time_sent.t == now\n', '')],
  'in published'),
 ('Added after review round 4: the claim does not bound the time that the last answer took',
  [('ports/wg/handshake.rs', '        &&& self.last_rtt matches Some(ms) ==> ms * 1_000_000 <= now - first\n', '')],
  'in published'),
 ('Added after review round 4: the contract of a reset lets it move the search for a slot',
  [('ports/wg/tunn.rs',
    '        ensures self.ready(*host), self.ran(*old(self), *old(host), *host), self.done(*old(self)) == seq![Event::Reset { reading: host.clock() }], self.stays(*old(self)),\n',
    '        ensures self.ready(*host), self.ran(*old(self), *old(host), *host), self.done(*old(self)) == seq![Event::Reset { reading: host.clock() }], self.handshake.last_rtt == old(self).handshake.last_rtt,\n')],
  'in contracts'),
 ('Added after review round 4: a header is copied with the counter 0 (`Clone` written by hand)',
  [('ports/wg/packet.rs',
    '#[derive(Clone, Copy)]\npub struct WgDataHeader { pub receiver_idx: u32, pub counter: u64 }\n',
    '#[derive(Copy)]\n'
    'pub struct WgDataHeader { pub receiver_idx: u32, pub counter: u64 }\n'
    '\n'
    'impl Clone for WgDataHeader {\n'
    '    fn clone(&self) -> (h: Self) {\n'
    '        WgDataHeader { receiver_idx: self.receiver_idx, counter: 0 }\n'
    '    }\n'
    '}\n')],
  'in contracts'),
 ('Added after review round 4: assert(false) at the end of goes_on',
  [('ports/wg/notes.rs', '    wraps_small(a);\n    wraps_small(b);\n', '    wraps_small(a);\n    wraps_small(b);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of counted_more',
  [('ports/wg/notes.rs',
    '    goes_on(rx, r, octets_shaken(es) + octets_got(sent), shaken(e) + octets_got(out));\n',
    '    goes_on(rx, r, octets_shaken(es) + octets_got(sent), shaken(e) + octets_got(out));\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of nothing_counted',
  [('ports/wg/notes.rs',
    '    assert(es.drop_last() =~= seq![]);\n    wraps_small(0);\n',
    '    assert(es.drop_last() =~= seq![]);\n    wraps_small(0);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of nothing_kept',
  [('ports/wg/notes.rs', '    reveal_with_fuel(shown_times, 2);\n', '    reveal_with_fuel(shown_times, 2);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of shown_more',
  [('ports/wg/notes.rs',
    '    assert(times_of(a, v.insert(now))) by { reveal(times_of); }\n',
    '    assert(times_of(a, v.insert(now))) by { reveal(times_of); }\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of time_set',
  [('ports/wg/notes.rs',
    'x == 0 || x == a.timers@[0] ==> no_new_time(a, b),\n{\n    reveal(times_of);\n',
    'x == 0 || x == a.timers@[0] ==> no_new_time(a, b),\n{\n    reveal(times_of);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of session_time_set',
  [('ports/wg/notes.rs',
    '    ensures times_from(a, b, x as nat),\n{\n    reveal(times_of);\n',
    '    ensures times_from(a, b, x as nat),\n{\n    reveal(times_of);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of forgotten',
  [('ports/wg/notes.rs',
    '    ensures no_new_time(a, b), a.wf() ==> b.wf(),\n{\n    reveal(times_of);\n',
    '    ensures no_new_time(a, b), a.wf() ==> b.wf(),\n{\n    reveal(times_of);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of clock_on',
  [('ports/wg/timers.rs', '    times_on(a, b, c, now as nat);\n}\n', '    times_on(a, b, c, now as nat);\n    assert(false);\n}\n')],
  None),
 ('Added after review round 4: assert(false) at the end of searched_once',
  [('ports/wg/ring.rs',
    '    ensures searches(searched(n, current), made + 1),\n{\n',
    '    ensures searches(searched(n, current), made + 1),\n{\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of still_timely',
  [('ports/wg/handshake.rs',
    '        b.stamper.instant_at_start == a.stamper.instant_at_start,\n    ensures b.timely(m),\n{\n',
    '        b.stamper.instant_at_start == a.stamper.instant_at_start,\n    ensures b.timely(m),\n{\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of tried_then',
  [('ports/wg/handshake.rs', '    else { assert(prefix + es =~= prefix); }\n', '    else { assert(prefix + es =~= prefix); }\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of round_trip_fits',
  [('ports/wg/handshake.rs',
    '    ensures round_trip(sent, now) * 1_000_000 <= now - sent,\n{\n',
    '    ensures round_trip(sent, now) * 1_000_000 <= now - sent,\n{\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of Tunn::noted',
  [('ports/wg/tunn.rs',
    '        shown_more(old.timers, self.timers, old.journal.events(), e, self.s().clock);\n',
    '        shown_more(old.timers, self.timers, old.journal.events(), e, self.s().clock);\n        assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of Tunn::starts',
  [('ports/wg/tunn.rs',
    '        self.indices_held(self.s().sessions);\n    }\n\n    pub proof fn may_take',
    '        self.indices_held(self.s().sessions);\n        assert(false);\n    }\n\n    pub proof fn may_take')],
  None),
 ('Added after review round 4: assert(false) at the end of Tunn::restarted',
  [('ports/wg/tunn.rs',
    '        self.noted(mid, e, 0, 0);\n        fed_one(e, h1, h2);\n',
    '        self.noted(mid, e, 0, 0);\n        fed_one(e, h1, h2);\n        assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of times_fixed',
  [('ports/wg/published.rs',
    '    if let Some(x) = t.timers.want_handshake { shown_is(es, x as nat); }\n',
    '    if let Some(x) = t.timers.want_handshake { shown_is(es, x as nat); }\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of shown_is',
  [('ports/wg/published.rs',
    '                assert(es.drop_last().take(k) =~= es.take(k));\n            }\n        }\n    }\n',
    '                assert(es.drop_last().take(k) =~= es.take(k));\n            }\n        }\n    }\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of counts_fixed',
  [('ports/wg/published.rs',
    '    ensures\n'
    '        t.tx_bytes == octets_out(t.journal.sent@@) as int % (usize::MAX + 1),\n'
    '        t.rx_bytes == (octets_shaken(t.journal.events()) + octets_got(t.journal.sent@@)) as int % (usize::MAX + 1),\n'
    '{\n'
    '    reveal(counted);\n',
    '    ensures\n'
    '        t.tx_bytes == octets_out(t.journal.sent@@) as int % (usize::MAX + 1),\n'
    '        t.rx_bytes == (octets_shaken(t.journal.events()) + octets_got(t.journal.sent@@)) as int % (usize::MAX + 1),\n'
    '{\n'
    '    reveal(counted);\n'
    '    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of octets_fixed',
  [('ports/wg/published.rs',
    '    assert(v.push(m).drop_last() =~= v);\n    assert(es.push(e).drop_last() =~= es);\n',
    '    assert(v.push(m).drop_last() =~= v);\n    assert(es.push(e).drop_last() =~= es);\n    assert(false);\n')],
  None),
 ('Added after review round 4: assert(false) at the end of tunnel_statistics',
  [('ports/wg/contracts.rs', '    proof { reveal(counted); }\n', '    proof { reveal(counted); }\n        proof { assert(false); }\n')],
  None),
 ('Added after review round 4: assert(false) at the end of copied',
  [('ports/wg/contracts.rs',
    '    (p.clone(), r.clone(), i.clone(), n.clone(), k.clone(), h.clone())\n',
    '    let c = (p.clone(), r.clone(), i.clone(), n.clone(), k.clone(), h.clone());\n    assert(false);\n    c\n')],
  None)]
