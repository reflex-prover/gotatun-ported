"""The wrong versions of the case that Verus must reject, and the other versions that it must accept.

A control is (label, edits, how). An edit is (path under src/, old text, new text); the old text occurs once. `how`:
  None     verify the module of the edited file only
  "whole"  verify the whole case: the change breaks its users
  "in M"   verify module M only
  "ok"     the change must verify
  "gate"   scripts/wg/gates.py, which reads the text, must reject it: Verus has nothing to say of it
What Verus must report for each is in expected.json."""
import wrong_ports

P = "ports/wg/"
M = "protocol/WireGuard/"
T, H, S, I, J, R, E = (P + f + ".rs" for f in ("tunn", "handshake", "session", "timers", "journal", "run", "exec_bridge"))
FALSE = "        proof { assert(false); }\n"
# Without these, Verus runs out of its budget before it says that the change is wrong.
HIDES = "        hide(run);\n        hide(legal);\n        hide(outs);\n"
QUEUE_MATCH = ("        let ghost (t0, h0, s0) = (*self, *host, self.s());\n"
               "        match self.encapsulate_with_session::<H>(packet, Ghost(from)) {")
QUEUE_HINTS = (T, QUEUE_MATCH, "        hide(legal);\n        hide(outs);\n        hide(Journal::kept);\n        hide(in_turn);\n" + QUEUE_MATCH)
QUEUE_RETURN = "                match r { Some(p) => Some(WgKind::HandshakeInit(p)), None => None }\n"
QUEUE_REVEAL = "                proof { reveal(outs); }\n" + QUEUE_RETURN

# Check 4. Change only the ghost witness after device. Keep the old rows,
# reactions, host records and executable result. In a one-tunnel run a
# SetKeepalive overwrites the invented value immediately.
ALTER_OPENING = """
/// A single setup where the first operation replaces its initial setting.
spec fn alter<R: Rng>(a: Tunn<R>) -> Tunn<R> {
    Tunn { timers: super::timers::Timers { persistent_keepalive: Some(1_000_000_000u128), ..a.timers }, ..a }
}
proof fn alter_ready<R: Rng,H: Host>(a: Tunn<R>, h:H)
    requires a.ready(h),
    ensures alter(a).ready(h), alter(a).s() == a.s(),
{
    reveal(super::notes::times_of);
    assert(alter(a).state() == a.state());
    assert(alter(a).ok());
}

proof fn alter_step<R: Rng,H: Host>(a: Seq<Tunn<R>>, b: Seq<Tunn<R>>, request:(usize, Op),got:Got,es:Seq<crate::protocol::WireGuard::state::Event>,h:H,h1:H)
    requires a.len()==1, request.0==0, request.1 is SetKeepalive, concrete_step(a,b,request,got,es,h,h1),
        got is Nothing,
    ensures concrete_step(a.update(0,alter(a[0])),b,request,got,es,h,h1),
{
    hide(Tunn::went);
    hide(Tunn::done);
    hide(crate::ports::wg::journal::Journal::did);
    hide(crate::ports::wg::tunn::fed);
    let u = a.update(0,alter(a[0]));
    assert(b =~= u.update(0,b[0]));
    assert(b[0].went(u[0],h,h1)) by { reveal(Tunn::went); reveal(Tunn::done); }
    assert(b[0].done(u[0]) == es) by { reveal(Tunn::done); }
}

spec fn altered<R:Rng,H:Host>(t:Trace<H,R>) -> Trace<H,R> {
    Trace { tunnels:t.tunnels.update(0,t.tunnels[0].update(0,alter(t.tunnels[0][0]))), ..t }
}
proof fn alter_rows<R:Rng,H:Host>(ops: Seq<(usize,Op)>,g:Seq<Got>,t:Trace<H,R>,v:Seq<Tunn<R>>)
    requires ops.len()==1, ops[0].0==0, ops[0].1 is SetKeepalive, g.len()==1, g[0] is Nothing, t.did.len()==1, t.hosts.len()==2, t.states.len()==2, t.states[0].len()==1, concrete_run(ops,g,t,v),
    ensures concrete_run(ops,g,altered(t),v), t.tunnels.len()==2, t.tunnels[0].len()==1,
{
    hide(Tunn::ready);
    hide(concrete_step);
    let u=altered(t);
    assert(snapshot(t.tunnels[0], t.states[0], t.hosts[0]));
    assert(snapshot(t.tunnels[1], t.states[1], t.hosts[1]));
    let k:int = 0;
    assert(concrete_step(t.tunnels[k],t.tunnels[k+1],ops[0],g[0],t.did[0],t.hosts[0],t.hosts[1]));
    alter_ready(t.tunnels[0][0],t.hosts[0]);
    alter_step(t.tunnels[0],t.tunnels[1],ops[0],g[0],t.did[0],t.hosts[0],t.hosts[1]);
    assert(u.tunnels.last()==v);
    assert forall|k:int| 0<=k<g.len() implies #[trigger] concrete_step(u.tunnels[k],u.tunnels[k+1],ops[k],g[k],u.did[k],u.hosts[k],u.hosts[k+1]) by { assert(k==0); }
    assert(snapshot(u.tunnels[0], u.states[0], u.hosts[0]));
    assert forall|k: int| 0 <= k <= g.len() implies #[trigger] snapshot(u.tunnels[k],u.states[k],u.hosts[k]) by { if k != 0 { assert(k==1); } }
}

proof fn alter_effects<R:Rng,H:Host>(ops: Seq<(usize,Op)>,g:Seq<Got>,t:Trace<H,R>,xs:Seq<Setup<R>>,h:H)
    requires xs.len()==1, ops.len()==1, ops[0].0==0, ops[0].1 is SetKeepalive,
        run_right(ops,g,t), opened_right(xs,1,t,h,t.hosts[0]),
    ensures run_right(ops,g,altered(t)), opened_right(xs,1,altered(t),h,t.hosts[0]), g.len()==1, g[0] is Nothing, t.states.len()==2, t.hosts.len()==2, t.did.len()==1,
{
    hide(crate::ports::wg::journal::legal);
    hide(crate::ports::wg::journal::run);
    hide(crate::ports::wg::tunn::fed);
    assert(call_right(ops,g,t,0));
    assert(call_right(ops,g,altered(t),0));
    assert forall |k:int| 0<=k<ops.len() implies #[trigger] call_right(ops,g,altered(t),k) by { assert(k==0); }
}
"""
RETURN_ALTERED = """
    let ghost mut u = r.2@;
    proof {
        let t = r.2@;
        if ops@.len() == 1 && setups@.len() == 1 && ops@[0].1 is SetKeepalive && setups@[0].keepalive is None {
            assert(ops@[0].0 == 0);
            alter_effects(ops@,r.1@,t,setups@,*old(host));
            alter_rows(ops@,r.1@,t,r.0@);
            u = altered(t);
            assert(u.tunnels[0][0] == alter(t.tunnels[0][0]));
            assert(t.tunnels[0][0].handshake.last_rtt is None);
            assert forall|j:int| 0<=j<setups@.len() implies (#[trigger] u.tunnels[0][j]).handshake.last_rtt is None by { assert(j==0); }
            assert(chosen(setups@[0],seq![],0).every is None);
            assert(u.tunnels[0][0].settings().every != chosen(setups@[0],seq![],0).every);
        }
    }
    (r.0, r.1, Ghost(u), r.3, r.4, r.5)
"""
OPENING_SETTINGS = "        forall|j: int| 0 <= j < setups@.len() ==> (#[trigger] r.2@.tunnels[0][j]).settings() == chosen(setups@[j], seq![], j),\n"

# Check 5. The old theorem accepted this executable extra draw and the
# matching substitution of the pre-draw history for the reported one.
EXTRA_DRAW = """    let ghost start = indices;
    let mut indices = indices;
    let empty = ops.len() == 0 && setups.len() > 0;
    if empty {
        let _ = indices.next_u32();
        assert(indices.rolled().len() == start.rolled().len() + 1);
    }
    let r = device(host, indices, setups, ops);"""
OMIT_DRAW = """    let ghost mut d = r.3@;
    proof {
        if empty {
            reveal(draws_right);
            reveal(run_right);
            let ts = r.0@;
            let a = journals(ts);
            let t = r.2@;
            assert(t.did.len() == 0);
            assert forall|j: int| 0 <= j < a.len() implies (#[trigger] d.places[j]).len() == 0 by {
                assert(logged(ts[j].journal, t.opened[j], theirs(ops@, t.did, j)));
                assert(theirs(ops@, t.did, j).len() == 0);
                assert(a[j] == seq![t.opened[j]]) by { assert(a[j] =~= seq![t.opened[j]]); }
                assert(opens(setups@[j], t.opened[j], *old(host), t.hosts[0]));
                assert(a[j].last() is Open);
                assert(a[j].drop_last().len() == 0);
                reveal_with_fuel(super::journal::indexes, 2);
                assert(super::journal::indexes(a[j]).len() == 0);
            }
            d = Draws { dice: start, places: d.places };
            assert(start.rolled().take(start.rolled().len() as int) =~= start.rolled());
            assert(draws_right(d, start.rolled(), a));
            assert(r.4.id().before.len() == d.dice.rolled().len() + 1);
        }
    }
    (r.0, r.1, r.2, Ghost(d), r.4, r.5)
}"""

# Show the surviving conjunct alongside each omission in the evidence.
ORIGIN = "        r.4.id().before == indices.rolled(), r.4.id().pages == setups@.len(),"
PAGES_ONLY = "        r.4.id().pages == setups@.len(),"
OBSERVATION = "        r.5@.id() == r.4.id().observation, r.5@@ == r.3@.dice.rolled(),"
HISTORY_ONLY = "        r.5@@ == r.3@.dice.rolled(),"

CASES = [
    ("index history: consume and omit a draw before opening idle tunnels", [
        (E, "    let r = device(host, indices, setups, ops);", EXTRA_DRAW),
        (E, "    r\n}", OMIT_DRAW)], "whole"),
    ("index history: omit table origin in device", [(R, ORIGIN, PAGES_ONLY)], "in exec_bridge"),
    ("index history: omit table origin in the theorem", [(E, ORIGIN, PAGES_ONLY)], "in published"),
    ("index history: omit the common table in the theorem", [
        (E, "handshake.index_table.id() == r.4.id()\n            && r.0@[j].journal.page@.id()", "journal.page@.id()")], "in published"),
    ("index history: omit the page count in the theorem", [(E, " r.4.id().pages == setups@.len(),", "")], "in published"),
    ("index history: omit the page key in the theorem", [(E, " && r.0@[j].journal.page@.key() == j", "")], "in published"),
    ("index history: omit the page positions in the theorem", [
        (E, "\n            && r.3@.places[j] == places(r.0@[j].journal.page@)", "")], "in published"),
    ("index history: omit the observation identity in the theorem", [(E, OBSERVATION, HISTORY_ONLY)], "in published"),
    ("index history: omit the final history equality in the theorem", [(E, " r.5@@ == r.3@.dice.rolled(),", "")], "in published"),
    ("index history: leave the receipt at the initial sequence", [
        (R, "    proof { g.observed.borrow_mut().update(receipt, g.rng.rolled()); }\n", "")], None),
    ("index history: skip agreement with the locked observation", [
        (P + "published.rs", "    observed.agree(receipt);\n", "")], None),
    ("index history: project values instead of positions on journal pages", [
        (R, "page.value().map_values(|x: (nat, u32)| x.0)", "page.value().map_values(|x: (nat, u32)| x.1 as nat)")], "in definitions"),
    ("index history: permit a longer generator history with unchanged pages", [
        (P + "index_table.rs", "t.rng.rolled() == t.observed@@ ||", "t.rng.rolled().len() >= t.observed@@.len() ||")], "in published"),
    ("index history: construct a second receipt authority", [
        (P + "index_table.rs", "        let tracked (observed, receipt) =",
         "        let tracked extra = GhostVarAuth::<Seq<u32>>::new(rng.rolled());\n        let tracked (observed, receipt) =")], "gate"),
    ("opening trace: replace None before an overwriting setter", [
        (E, "verus! {", "verus! {\n" + ALTER_OPENING),
        (E, "\n    r\n}", RETURN_ALTERED + "}")], "whole"),
    ("opening trace: omit the setup equality in device", [(R, OPENING_SETTINGS, "")], "in exec_bridge"),
    ("opening trace: omit the setup equality in the theorem", [(E, OPENING_SETTINGS, "")], "in published"),
    # Check complete definitions, including changes that would preserve a one-way consequence.
    ("definition: logged omits the journal invariant", [
        (R, "&&& j.inv() && j.events() == seq![opened] + es", "&&& j.events() == seq![opened] + es")], "in definitions"),
    ("definition: the journal invariant omits numbering", [
        (J, "self.kept() && self.numbered()", "self.kept()")], "in definitions"),
    ("definition: did drops the growth relation", [
        (J, "self.inv() && self.grew(old, es)", "self.inv()")], "in definitions"),
    ("definition: growth permits a change of page", [
        (J, "&&& self.page@.id() == old.page@.id() && self.page@.key() == old.page@.key()", "&&& self.page@.id() == old.page@.id()")], "in definitions"),
    ("definition: growth loses the log prefix", [
        (J, "        &&& log_grows::<P>(old.log@@, self.log@@)\n", "")], "in definitions"),
    ("definition: ok omits the statistics invariant", [
        (T, "self.journal.inv() && self.wf() && self.state_match() && self.notes_ok()", "self.journal.inv() && self.wf() && self.state_match()")], "in definitions"),
    ("definition: openings require an extra steady reading", [
        (R, "&&& h1.looks() == h0.looks() + 2 * n", "&&& h1.looks() == h0.looks() + 2 * n + 1")], "in definitions"),
    ("definition: allocation omits skipped draws", [
        (R, "    &&& forall|n: int| before.len() <= n < given.len() ==> #[trigger] accounted(given, d.places, n)\n", "")], "in definitions"),
    # Independent check 3. Keep the reviewer edits, scoping the first proof to the two view facts.
    ("device trace: change the initiator flag in call after a refusal", [
        (R, "        Op::Incoming(m) => Got::Handled(t.handle_incoming_packet(m, host)),", """        Op::Incoming(m) => {
            let r = t.handle_incoming_packet(m, host);
            if let TunnResult::Err(_) = &r {
                let ghost prev = *t;
                t.timers.is_initiator = !t.timers.is_initiator;
                assert(t.ok() && t.state() =~= prev.state()) by {
                    reveal(Tunn::ok);
                    reveal(super::notes::times_of);
                    assert(prev.ok());
                    assert(t.state() =~= prev.state());
                    assert(t.ok());
                    assert(t.timers.is_initiator != prev.timers.is_initiator);
                }
            }
            Got::Handled(r)
        },""")], "whole"),
    ("device trace: redate the current attempt after separation", [
        (R, "    part_all(&mut x, v, Ghost(table.id()));", """    part_all(&mut x, v, Ghost(table.id()));
    let ghost prev = x;
    if let HandshakeState::InitSent(a) = &mut x.handshake.state {
        a.time_sent = x.handshake.stamper.instant_at_start;
    }
    proof {
        reveal(Tunn::ok);
        reveal(Tunn::settings);
        assert(x.handshake.pending() =~= prev.handshake.pending());
        assert(x.state() =~= prev.state());
        assert(x.settings() == prev.settings());
        assert(x.ok());
        assert(prev.handshake.timely(host.clock()));
        assert(x.handshake.timely(host.clock()));
    }""")], "whole"),
    ("device trace: drop the last round trip after separation", [
        (R, "    part_all(&mut x, v, Ghost(table.id()));", """    part_all(&mut x, v, Ghost(table.id()));
    let ghost prev = x;
    x.handshake.last_rtt = None;
    proof {
        reveal(Tunn::ok);
        reveal(Tunn::settings);
        assert(x.state() =~= prev.state());
        assert(x.settings() == prev.settings());
        assert(x.ok());
        assert(prev.handshake.timely(host.clock()));
        assert(x.handshake.timely(host.clock()));
    }""")], "whole"),
    ("device trace: change a timer on refusal before recording the row", [
        (R, "    assert(x == post);", """    assert(x == post);
    if let Got::Handled(TunnResult::Err(_)) = &got {
        x.timers.is_initiator = !x.timers.is_initiator;
        proof {
            reveal(Tunn::ok);
            reveal(super::notes::times_of);
            assert(x.state() =~= post.state());
            assert(x.ok());
        }
    }""")], "whole"),
    ("device trace: omit the dispatch refusal frame", [
        (R, "        got matches Got::Handled(TunnResult::Err(_)) ==> *t == (Tunn { journal: t.journal, ..*old(t) }),\n", ""),
        (P + "contracts.rs", "    call(t, op, host)\n",
         """    hide(Tunn::ok);
    hide(Tunn::went);
    hide(answers);
    let got = call(t, op, host);
    proof {
        assert(got matches Got::Handled(TunnResult::Err(_)) ==> *t == (Tunn { journal: t.journal, ..*old(t) }));
        reveal(Tunn::ok);
        reveal(Tunn::went);
        reveal(answers);
    }
    got
""")], "in contracts"),
    ("device trace: omit the step refusal frame", [
        (R, "    &&& got matches Got::Handled(TunnResult::Err(_)) ==> b == (Tunn { journal: b.journal, ..a })\n", "")], "in published"),
    ("device trace: omit the concrete history from the theorem", [
        (E, "        concrete_run(ops@, r.1@, r.2@, r.0@),\n", "")], "in published"),
    ("the theorem omits the width of the state trace", [
        (E, "        forall|k: int| 0 <= k <= ops@.len() ==> (#[trigger] r.2@.states[k]).len() == setups@.len(),\n", "")], "in published"),
    # ---- what crosses is what the log records (guide section 11) ----
    ("a data message goes out with no record", [
        (T, "            let ghost e = Event::Send { from };\n            self.journal.act(Ghost(e));\n", "            let ghost e = Event::Send { from };\n")], None),
    ("a response goes out, and the record is of a refusal", [
        (T, "        proof {\n            t0.room(slot as int);\n            t0.absent(packet.sender_idx);\n            may_respond(s0, m, packet.sender_idx, host.drawn().last(), lost, gone);\n            one_drawn(t0.journal, self.journal, e, packet.sender_idx);\n        }\n        self.journal.act_with(Ghost(e));\n",
         "        self.journal.act(Ghost(Event::Refuse { m: Wire::Initiation(m) }));\n"),
        (T, "        hide(Journal::owes);\n        hide(Journal::kept);\n", "        hide(Journal::kept);\n")], None),
    ("an action is recorded without its guard", [
        (J, '        requires old(self).inv(), can(old(self).state(), e), index_of(e).len() == 0,\n        ensures\n            self.inv(), self.did(', '        requires old(self).inv(), index_of(e).len() == 0,\n        ensures\n            self.inv(), self.did(')], None),
    ("one response is recorded twice", [
        (T, "            fed_one(e, h0, *host);\n            assert(self.s().sessions[packet.sender_idx].since", "            fed_one(e, h0, *host);\n        }\n        self.journal.act(Ghost(e));\n        proof {\n            assert(self.s().sessions[packet.sender_idx].since")], None),
    ("what comes in is not recorded as received", [
        (J, "            self.input.borrow_mut().cross(seq![inputs(e)]);\n", "")], None),
    ("what goes out is not recorded as sent", [
        (J, "            self.output.borrow_mut().cross(outputs(s, e));\n", "")], None),
    ("the log says that a response went out, and the caller gets nothing", [
        (T, "Ok(TunnResult::WriteToNetwork(WgKind::HandshakeResp(packet)))", "Ok(TunnResult::Done)")], None),
    ("a packet of the peer is opened, and the caller gets an empty one", [
        (T, "        Ok(TunnResult::WriteToTunnel(decapsulated_packet))", "        Ok(TunnResult::WriteToTunnel(Packet::new()))")], None),
    ("a queued packet is taken from the queue and dropped", [
        (T, "                self.handle_outgoing_packet(packet, tun_mtu, Ghost(From::Queue { mtu: tun_mtu as nat }), host)\n",
         "                proof { did_nothing(self.journal); fed_nothing(*host, *host); }\n                None\n")], None),
    ("a message is refused without a word to the log", [
        (T, "                self.journal.act(Ghost(Event::Refuse { m: w }));\n", "")], None),
    # ---- the handshake's messages and keys are the paper's ----
    ("the initiation does not mix in the responder's static key", [
        (H, "        hash = b2s_hash::<H>(&hash, self.params.peer_static_public.as_bytes());\n        // initiator.ephemeral_private", "        // initiator.ephemeral_private")], None),
    ("the initiation's hash leaves out the ephemeral key", [
        (H, "        hash = b2s_hash::<H>(&hash, &handshake.unencrypted_ephemeral);\n", "")], None),
    ("the static key is sealed with nonce 1", [
        (H, "            &mut handshake.encrypted_static,\n            &key,\n            0,", "            &mut handshake.encrypted_static,\n            &key,\n            1,")], None),
    ("the timestamp is sealed under the key of the static key", [
        (H, "        let key = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);\n        // msg.encrypted_timestamp = AEAD(key, 0, TAI64N(), initiator.hash)\n        let timestamp", "        // msg.encrypted_timestamp = AEAD(key, 0, TAI64N(), initiator.hash)\n        let timestamp")], None),
    ("the initiation carries our ephemeral private key", [
        (H, "handshake.unencrypted_ephemeral = *x25519::PublicKey::from_secret::<H>(&ephemeral_private).as_bytes();", "handshake.unencrypted_ephemeral = ephemeral_private.0;")], None),
    ("the timestamp leaves out the time at which the tunnel was made", [
        (H, "let stamp = Instant::now(host).duration_since(self.instant_at_start) + self.duration_at_start;", "let stamp = Instant::now(host).duration_since(self.instant_at_start);")], None),
    ("the label of TAI64 is left out of the timestamp", [
        (H, "(stamp / 1_000_000_000) as u64 + TAI64_BASE", "(stamp / 1_000_000_000) as u64")], None),
    ("the response does not mix in the preshared key", [
        (H, "        let temp = b2s_hmac::<H>(&chaining_key, &self.params.preshared_key_bytes());\n        // responder.chaining_key = HMAC(temp, 0x1)\n        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);\n        // temp2 = HMAC(temp, responder.chaining_key || 0x2)\n        let temp2 = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);\n        // key = HMAC(temp, temp2 || 0x3)\n        let key = b2s_hmac2::<H>(&temp, &temp2, &[0x03]);\n        // responder.hash = HASH(responder.hash || temp2)\n        hash = b2s_hash::<H>(&hash, &temp2);\n        // msg.encrypted_nothing = AEAD(key, 0, [empty], responder.hash)\n        aead_chacha20_seal",
         "        let temp = b2s_hmac::<H>(&chaining_key, &[0u8; 32]);\n        // responder.chaining_key = HMAC(temp, 0x1)\n        chaining_key = b2s_hmac::<H>(&temp, &[0x01]);\n        // temp2 = HMAC(temp, responder.chaining_key || 0x2)\n        let temp2 = b2s_hmac2::<H>(&temp, &chaining_key, &[0x02]);\n        // key = HMAC(temp, temp2 || 0x3)\n        let key = b2s_hmac2::<H>(&temp, &temp2, &[0x03]);\n        // responder.hash = HASH(responder.hash || temp2)\n        hash = b2s_hash::<H>(&hash, &temp2);\n        // msg.encrypted_nothing = AEAD(key, 0, [empty], responder.hash)\n        aead_chacha20_seal")], None),
    ("the response does not prove who sends it", [
        (H, "                .diffie_hellman::<H>(&self.params.peer_static_public)\n                .as_bytes(),", "                .diffie_hellman::<H>(&peer_ephemeral_public)\n                .as_bytes(),")], None),
    ("the responder's two keys are exchanged", [
        (H, "(resp, Session::new(local_index, peer_index, temp2, temp3))", "(resp, Session::new(local_index, peer_index, temp3, temp2))")], None),
    ("the initiator's two keys are exchanged", [
        (H, "            sender_index,\n            temp3,\n            temp2,\n", "            sender_index,\n            temp2,\n            temp3,\n")], None),
    ("the initiator's session names its own index as the peer's", [
        (H, "            state.local_index,\n            sender_index,", "            state.local_index,\n            packet.receiver_idx,")], None),
    ("mac1 is keyed for ourselves", [
        (H, "        // msg.mac1 = MAC(HASH(LABEL_MAC1 || responder.static_public), msg[0:offsetof(msg.mac1)])\n        packet.mac1 = b2s_keyed_mac_16::<H>(&self.params.sending_mac1_key,",
         "        // msg.mac1 = MAC(HASH(LABEL_MAC1 || responder.static_public), msg[0:offsetof(msg.mac1)])\n        packet.mac1 = b2s_keyed_mac_16::<H>(self.params.static_public.as_bytes(),")], None),
    ("mac2 leaves out mac1", [
        (H, "        //msg.mac2 = MAC(initiator.last_received_cookie, msg[0:offsetof(msg.mac2)])\n        packet.mac2 = if let Some(cookie) = &self.cookies.write_cookie {\n            b2s_keyed_mac_16::<H>(cookie, packet.until_mac2().as_slice())",
         "        //msg.mac2 = MAC(initiator.last_received_cookie, msg[0:offsetof(msg.mac2)])\n        packet.mac2 = if let Some(cookie) = &self.cookies.write_cookie {\n            b2s_keyed_mac_16::<H>(cookie, packet.until_mac1().as_slice())")], None),
    ("a cookie is not used for the response", [
        (H, "        packet.mac1 = b2s_keyed_mac_16::<H>(&self.params.sending_mac1_key, packet.until_mac1().as_slice());\n\n        packet.mac2 = if let Some(cookie) = &self.cookies.write_cookie {\n            b2s_keyed_mac_16::<H>(cookie, packet.until_mac2().as_slice())\n        } else {",
         "        packet.mac1 = b2s_keyed_mac_16::<H>(&self.params.sending_mac1_key, packet.until_mac1().as_slice());\n\n        packet.mac2 = if let Some(cookie) = &self.cookies.write_cookie {\n            [0u8; 16]\n        } else {")], None),
    ("the last index and mac1 are not kept for a cookie", [
        (H, "        self.cookies.index = local_index;\n        self.cookies.last_mac1 = Some(packet.mac1);\n    }\n\n    // [port, T2] [port, T5]\n    fn init_mac1_and_mac2_resp", "        self.cookies.index = local_index;\n    }\n\n    // [port, T2] [port, T5]\n    fn init_mac1_and_mac2_resp")], None),
    ("the octets of a data message's nonce are in the other order", [
        (P + "bytes.rs", "le[0], le[1], le[2], le[3], le[4], le[5], le[6], le[7]", "le[7], le[6], le[5], le[4], le[3], le[2], le[1], le[0]")], None),
    ("the ephemeral key that is kept is not the one that was sent", [
        (H, "        let time_now = Instant::now(host);\n", "        let time_now = Instant::now(host);\n        let ephemeral_private = x25519::ReusableSecret::random_from_rng(host);\n")], None),
    # ---- a message is taken only if it is the peer's, and new ----
    ("an initiation of any peer is taken", [
        (H, "            return Err(WireGuardError::WrongKey);\n", "")], None),
    ("an initiation is taken twice", [
        (H, "            return Err(WireGuardError::WrongTai64nTimestamp);\n", "")], None),
    ("an initiation is taken again at the same timestamp", [
        (H, "(self.secs == other.secs) && (self.nano > other.nano)", "(self.secs == other.secs) && (self.nano >= other.nano)")], None),
    ("the greatest timestamp is not kept", [
        (H, "        self.last_handshake_timestamp = timestamp;\n", "")], None),
    ("a refused initiation moves the greatest timestamp", [
        (H, "        if !timestamp.after(&self.last_handshake_timestamp) {\n            // Possibly a replay\n", "        if !timestamp.after(&self.last_handshake_timestamp) {\n            self.last_handshake_timestamp = timestamp;\n")], None),
    ("a replay is told as a wrong key", [
        (H, "Err(WireGuardError::WrongTai64nTimestamp)", "Err(WireGuardError::WrongKey)")], None),
    ("an initiation that does not open is dropped in silence", [
        (T, "        let (packet, mut session) = self.handshake.receive_handshake_initialization(p, host, Tracked(self.turn.borrow_mut()), Tracked(self.journal.page.borrow_mut()))?;\n",
         "        let (packet, mut session) = match self.handshake.receive_handshake_initialization(p, host, Tracked(self.turn.borrow_mut()), Tracked(self.journal.page.borrow_mut())) { Ok(x) => x, Err(_) => return Ok(TunnResult::Done) };\n")], None),
    ("a response is taken without its proof", [
        (H, "        aead_chacha20_open::<H, 0>(&mut [], &key, 0, &packet.encrypted_nothing, &hash)?;\n", "        let _ = aead_chacha20_open::<H, 0>(&mut [], &key, 0, &packet.encrypted_nothing, &hash);\n")], None),
    ("a response to any index is taken for the last initiation", [
        (H, "            (HandshakeState::InitSent(s), _) if s.local_index.value() == packet.receiver_idx => s,", "            (HandshakeState::InitSent(s), _) => s,")], None),
    ("a response to the initiation before the last is not taken", [
        (H, "            (_, HandshakeState::InitSent(s)) if s.local_index.value() == packet.receiver_idx => s,\n", "")], None),
    ("the wrong one of two handshakes ends with a response", [
        (H, "            HandshakeState::InitSent(state) => state.local_index.value() == packet.receiver_idx,\n            _ => false,", "            HandshakeState::InitSent(state) => state.local_index.value() != packet.receiver_idx,\n            _ => false,")], None),
    ("a cookie for another index is taken", [
        (H, "        if packet.receiver_idx != local_index {\n            return Err(WireGuardError::WrongIndex);\n        }\n", "")], None),
    ("a cookie is opened without mac1", [
        (H, "H::xopen(&key, &packet.nonce, &packet.encrypted_cookie, &mac1)", "H::xopen(&key, &packet.nonce, &packet.encrypted_cookie, &no_aad())")], None),
    ("a cookie is opened under the label of mac1", [
        (H, "b2s_hash::<H>(&LABEL_COOKIE, self.params.peer_static_public.as_bytes())", "b2s_hash::<H>(&LABEL_MAC1, self.params.peer_static_public.as_bytes())")], None),
    ("a cookie is told as taken, and not kept", [
        (H, "        self.cookies.write_cookie = Some(cookie);\n", "")], None),
    ("whose initiation it is, before the key inside is opened", [
        (H, "        &packet.encrypted_static,\n        &hash,\n    )?;\n\n    Ok(HalfHandshake {", "        &packet.encrypted_static,\n        &hash,\n    );\n\n    Ok(HalfHandshake {")], None),
    # ---- data: counters, the window, the keys ----
    ("the send counter has no limit (fixed upstream in e4360e78)", [
        (S, "        if self.sending_key_counter >= REJECT_AFTER_MESSAGES {\n            return Err(packet);\n        }\n", "")], None),
    ("the send counter has 32 bits (fixed upstream in f20a1a3a)", [
        (S, "        self.sending_key_counter += 1;\n", "        self.sending_key_counter = (self.sending_key_counter as u32).wrapping_add(1) as u64;\n")], None),
    ("the send counter does not move", [
        (S, "        self.sending_key_counter += 1;\n", "")], None),
    ("data goes out with the index of the receiver's peer", [
        (S, "WgDataHeader { receiver_idx: self.sending_index,", "WgDataHeader { receiver_idx: self.receiving_index.value(),")], None),
    ("data is sealed under the key for receiving", [
        (S, "H::seal(&self.sender,", "H::seal(&self.receiver,")], None),
    ("the counter outside is not the one inside", [
        (S, "let nonce = counter_nonce(sending_key_counter);", "let nonce = counter_nonce(0);")], None),
    ("a counter at the limit is received", [
        (S, "        if counter >= REJECT_AFTER_MESSAGES {\n            return Err(WireGuardError::ConnectionExpired);\n        }\n", "")], None),
    ("a counter is not looked up before the message is opened", [
        (S, "        self.receiving_counter_quick_check(counter, Ghost(x))?;\n", "")], None),
    ("a counter is not marked as received", [
        (S, "        self.receiving_counter_mark(counter, Ghost(x))?;\n        Ok(packet)", "        Ok(packet)")], None),
    ("a counter is marked before the message opens", [
        (S, "        self.receiving_counter_quick_check(counter, Ghost(x))?;\n", "        self.receiving_counter_quick_check(counter, Ghost(x))?;\n        self.receiving_counter_mark(counter, Ghost(x))?;\n")], None),
    ("a repeated counter is taken", [
        (S, "            Err(WireGuardError::DuplicateCounter)\n        } else {\n            Ok(())\n        }\n    }\n\n    /// Marks", "            Ok(())\n        } else {\n            Ok(())\n        }\n    }\n\n    /// Marks")], None),
    ("a counter that is too old is taken", [
        (S, "        if counter + N_BITS < self.next {\n            // Drop if too far back\n            return Err(WireGuardError::InvalidCounter);\n        }\n        if self.check_bit(counter) {\n            Err", "        if self.check_bit(counter) {\n            Err")], None),
    ("the window is one word smaller", [
        (S, "        if counter + N_BITS < self.next {\n            // Drop if too far back\n            return Err(WireGuardError::InvalidCounter);\n        }\n        if self.check_bit(counter) {\n            Err", "        if counter + (N_BITS - 64) < self.next {\n            return Err(WireGuardError::InvalidCounter);\n        }\n        if self.check_bit(counter) {\n            Err")], None),
    ("counters that were skipped keep the bits of older ones", [
        (S, "                self.clear_word(i);\n", "")], None),
    ("the last counters that were skipped keep the bits of older ones", [
        (S, "                // Clear any remaining bits\n                let ghost was = self.bitmap@;\n                self.clear_bit(i);\n", "                // Clear any remaining bits\n                let ghost was = self.bitmap@;\n")], None),
    ("a jump ahead leaves the whole window as it was", [
        (S, "                self.bitmap[c] = 0;\n", "")], None),
    ("data is opened under the key for sending", [
        (S, "H::open(&self.receiver,", "H::open(&self.sender,")], None),
    ("data that does not open is told as repeated", [
        (S, "            None => return Err(WireGuardError::InvalidAeadTag),\n        };\n\n        let packet = Packet", "            None => return Err(WireGuardError::DuplicateCounter),\n        };\n\n        let packet = Packet")], None),
    ("data is opened under the session in use, whatever its index", [
        (T, "                    if s.receiving_index.value() == r_idx { found = Some(i); }", "                    if i == self.current % N_SESSIONS { found = Some(i); }")], None),
    ("data for an unknown index is not told", [
        (T, "        hide(Journal::numbered);\n        let ghost (t0, s0, m) =", "        hide(Journal::numbered);\n        hide(Journal::kept);\n        let ghost (t0, s0, m) ="),
        (T, "                return Err(WireGuardError::NoCurrentSession);\n", "                return Ok(Packet::new());\n")], None),
    # ---- which session is used, and for how long ----
    ("the peer's data never moves us to its session", [
        (T, "        hide(Journal::numbered);\n        let ghost (t0, s0, m) =", "        hide(Journal::numbered);\n        hide(Journal::kept);\n        let ghost (t0, s0, m) ="),
        (T, "        self.set_current_session(slot);\n\n        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes", "        self.timer_tick(TimeLastPacketReceived);\n        self.rx_bytes")], None),
    ("late data moves us back to an older session", [
        (T, "        if self.sessions[cur_slot % N_SESSIONS].is_none()\n            || self.timers.session_timers[new_slot % N_SESSIONS]\n                >= self.timers.session_timers[cur_slot % N_SESSIONS]\n        {\n            self.current = new_slot;\n        }\n", "        self.current = new_slot;\n")], None),
    ("a new session does not get the time at which it was made", [
        (I, "        self.timers.session_timers[session_idx % N_SESSIONS] = self.timers.get(TimeCurrent);\n", "")], None),
    ("a session is kept for a second more", [
        (I, "            if time_now - self.timers.session_timers[i] > REJECT_AFTER_TIME {", "            if time_now - self.timers.session_timers[i] > REJECT_AFTER_TIME + 1_000_000_000 {")], None),
    ("an old session is timed anew, and stays", [
        (I, "                if let Some(session) = self.sessions[i].take() {\n                    session.free(Tracked(self.turn.borrow_mut()));\n                }\n                self.timers.session_timers[i] = time_now;", "                self.timers.session_timers[i] = time_now;")], None),
    ("the timers do not look at the sessions", [
        (I, "        self.update_session_timers(now);\n", "")], None),
    ("the timers forget the time", [
        (I, "        self.timers.set(TimeCurrent, now);\n", "")], None),
    ("the clock goes back", [
        (I, "            .unwrap_or(0)\n            .max(self.get(TimeCurrent))\n", "            .unwrap_or(0)\n")], None),
    ("keys are kept past nine minutes", [
        (I, "            if now - session_established >= REJECT_AFTER_TIME * 3 {", "            if now - session_established >= REJECT_AFTER_TIME * 4 {")], None),
    ("an attempt goes on past 90 seconds", [
        (I, "                if now - handshake_started >= REKEY_ATTEMPT_TIME {", "                if now - handshake_started >= REKEY_ATTEMPT_TIME + REKEY_TIMEOUT {")], None),
    ("giving up is not told", [
        (I, '            if self.handshake.is_expired() {\n'
         '                proof {\n'
         '                    self.clocked(t0, h0, h1, e);\n'
         '                    did_nothing(self.journal);\n'
         '                    fed_nothing(h1, h1);\n'
         '                    none_new(self.handshake, self.handshake, h1.clock());\n'
         '                    timers_end(t0, *self, *self, h0, h1, h1, e, seq![], Err(WireGuardError::ConnectionExpired));\n'
         '                }\n'
         '                return Err(WireGuardError::ConnectionExpired);\n'
         '            }\n',
         '            if self.handshake.is_expired() {\n                return Ok(None);\n            }\n')], None),
    ("a cookie is used for as long as one likes", [
        (I, "                self.handshake.clear_cookie();\n", "")], None),
    ("the timers send an octet where nothing is due", [
        (I, "                Packet::new(), Ghost(From::Timer), host,", "                Packet { buf: vec![0u8] }, Ghost(From::Timer), host,")], None),
    ("a second attempt does not start its own 90 seconds", [
        (T, "        if starting_new_handshake {\n            self.timer_tick(TimeLastHandshakeStarted);\n        }\n", "")], None),
    ("a retry starts the 90 seconds again", [
        (T, "        hide(initiates);\n        hide(Journal::numbered);", "        hide(in_turn);\n        hide(initiates);\n        hide(Journal::numbered);"),
        (T, "        if starting_new_handshake {\n            self.timer_tick(TimeLastHandshakeStarted);\n        }\n", "        self.timer_tick(TimeLastHandshakeStarted);\n")], None),
    ("a reset keeps the sessions", [
        (I, "        self.drop_sessions();\n\n        self.packet_queue.clear();", "        self.packet_queue.clear();")], None),
    ("a reset keeps the handshake under way", [
        (T, "        self.handshake.reset(Tracked(self.turn.borrow_mut()));\n", "")], None),
    ("a new private key keeps the sessions", [
        (T, "        let ghost s0 = self.s();\n        proof { self.indices_held(s0.sessions); }\n        self.handshake\n",
         HIDES + "        let ghost s0 = self.s();\n        proof { self.indices_held(s0.sessions); }\n        self.handshake\n"),
        (T, "            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));\n        self.drop_sessions();\n", "            .set_static_private::<H>(static_private, static_public, Tracked(self.turn.borrow_mut()));\n")], None),
    ("a new private key keeps the shared secret of the old one", [
        (H, "\n        self.static_shared = self.static_private.diffie_hellman::<H>(&self.peer_static_public);\n    }\n\n    // [port, T11] [port, T14]\n    fn set_preshared_key", "    }\n\n    // [port, T11] [port, T14]\n    fn set_preshared_key")], None),
    ("a new preshared key is not used", [
        (H, "        self.params.set_preshared_key(preshared_key);\n", "")], None),
    # ---- the caller's packets ----
    ("a packet that cannot be sent is dropped", [
        (T, "            self.packet_queue.push_back(packet);\n", "")], None),
    ("the newest packet goes out first", [
        (T, "        let p = self.packet_queue.pop_front();", "        let p = self.packet_queue.pop_back();")], None),
    ("the queue holds a packet fewer", [
        (T, "        if self.packet_queue.len() < MAX_QUEUE_DEPTH {", "        if self.packet_queue.len() + 1 < MAX_QUEUE_DEPTH {")], None),
    ("a packet is not padded", [
        (T, "    packet.buf.resize(padded_packet_len, 0);\n", "")], None),
    ("a packet is padded past the MTU", [
        (T, "next_multiple_of_16(packet.len()).min(mtu).max(packet.len())", "next_multiple_of_16(packet.len()).max(packet.len())")], None),
    ("a packet longer than the MTU is cut", [
        (T, "next_multiple_of_16(packet.len()).min(mtu).max(packet.len())", "next_multiple_of_16(packet.len()).min(mtu)")], None),
    ("a packet is padded with ones", [
        (T, "    packet.buf.resize(padded_packet_len, 0);\n", "    packet.buf.resize(padded_packet_len, 1);\n")], None),
    ("a packet waits, and no handshake is begun", [
        QUEUE_HINTS, (T, QUEUE_RETURN, QUEUE_REVEAL),
        (T, "                let r = self.format_handshake_initiation(false, host);\n", "                let r: Option<WgHandshakeInit> = None;\n")], None),
    # ---- indices ----
    ("an index that is in use is given out", [
        (P + "index_table.rs", "            if g.used.insert(idx) {", "            if g.used.insert(idx) || true {")], None),
    ("nothing shows that two tunnels share no index", [
        (R, "        part(x, &v[m]);\n", "")], None),
    ("the driver gives back another answer than the call's", [
        (R, "        gots.push(got);\n", "        gots.push(Got::Nothing);\n")], None),
    ("the driver makes a call on the next tunnel", [
        (R, "    let mut x = v.remove(j);\n    let ghost x0", "    let mut x = v.remove(if j + 1 < v.len() { j + 1 } else { j });\n    let ghost x0")], None),
    # ---- the views and the claim ----
    ("a preshared key is viewed as none", [
        (P + "psk.rs", "open spec fn view(&self) -> Bytes { self.0@ }", "open spec fn view(&self) -> Bytes { zeros(32) }")], "in published"),
    ("a data message is viewed without its counter", [
        (P + "packet.rs", "counter: self.header.counter, packet", "counter: 0, packet")], "whole"),
    ("a response is viewed without mac2", [
        (P + "published.rs", "pub proof fn slots_fixed", "#[verifier::spinoff_prover]\npub proof fn slots_fixed"),
        (P + "packet.rs", "            mac1: self.mac1@, mac2: self.mac2@,\n        }\n    }\n}\n\nimpl View for WgCookieReply", "            mac1: self.mac1@, mac2: zeros(16),\n        }\n    }\n}\n\nimpl View for WgCookieReply")], "in published"),
    ("a replay and a wrong key are one and the same to the claim", [
        (P + "errors.rs", "        WireGuardError::WrongTai64nTimestamp => Some(Why::Replayed),", "        WireGuardError::WrongTai64nTimestamp => Some(Why::WrongKey),")], "in published"),
    ("the claim forgets what the caller is given", [
        (T, "    &&& es.len() == 1 && given(r) == outputs(s, es[0])\n", "    &&& es.len() == 1\n")], "in published"),
    ("the claim forgets why a message is refused", [
        (T, "Some(y) => seq![Msg::Refused(y)], None => seq![] }", "Some(y) => seq![Msg::Refused(Why::Forged)], None => seq![] }")], "in published"),
    ("the claim forgets that the timers tell when they give up", [
        (T, "    &&& {\n        let t = advance(s, es[0]);\n        if t.gave_up {\n            r == Err::<Option<WgKind>, WireGuardError>(WireGuardError::ConnectionExpired) && if", "    &&& {\n        let t = advance(s, es[0]);\n        if t.gave_up {\n            if")], "in published"),
    ("the claim forgets where the ephemeral keys come from", [
        (T, "    &&& after.drawn() == before.drawn() + secrets(es) && after.dates() == before.dates()\n", "    &&& after.dates() == before.dates()\n")], "in published"),
    ("the claim forgets that nobody asked for the time of day", [
        (T, "secrets(es) && after.dates() == before.dates()\n", "secrets(es)\n")], "in published"),
    ("the claim forgets that nobody waited for the clock", [
        (T, "    &&& before.clock() <= after.clock() && after.looks() <= before.looks() + 2 * es.len()\n", "    &&& before.clock() <= after.clock()\n")], "in published"),
    ("the claim forgets how often the clock was read when the tunnels were opened", [
        (R, "    &&& h1.looks() == h0.looks() + 2 * n\n", "")], "in published"),
    ("the claim forgets the numbers that were passed over", [
        (R, "    &&& forall|n: int| before.len() <= n < given.len() ==> #[trigger] accounted(given, d.places, n)\n", "")], "in published"),
    ("the claim forgets in which order a tunnel took its numbers", [
        (R, "    &&& forall|j: int, i: int, l: int| 0 <= j < all.len() && 0 <= i < l < d.places[j].len() ==> #[trigger] d.places[j][i] < #[trigger] d.places[j][l]\n", "")], "in published"),
    ("the table forgets the numbers that were passed over", [
        (P + "index_table.rs", "    &&& forall|n: int| id.before.len() <= n < rolled.len() ==> was_taken(b, n as nat, #[trigger] rolled[n])\n", "")], "in published"),
    ("the claim forgets that the caller set a preshared key", [
        (R, "        Op::SetPsk(shared) => Settings { shared, ..s },\n", "")], "in published"),
    ("the claim takes the settings from the next tunnel's calls too", [
        (R, "        if ops.last().0 == j { tuned(s, ops.last().1) } else { s }\n", "        tuned(s, ops.last().1)\n")], "in published"),
    ("the claim forgets that the preshared key stays", [
        (T, "        Settings { every: self.timers.persistent_keepalive, params: self.timers.params, shared: self.handshake.params.preshared_key }\n",
         "        Settings { every: self.timers.persistent_keepalive, params: self.timers.params, shared: None }\n")], "in published"),
    ("the claim forgets that a refused message changes nothing", [
        wrong_ports.REFUSAL_FRAME,
        (T, '            r is Err ==> *self == (Tunn { journal: self.journal, ..*old(self) }),\n            self.moves_on(', '            self.moves_on(')], "in contracts"),
    ("the claim forgets when the clock was read", [
        (T, "    &&& forall|k: int| 0 <= k < es.len() ==> (reading_of(#[trigger] es[k]) matches Some(r) ==> before.clock() <= r <= after.clock())\n", "")], "in published"),
    ("the claim forgets that a packet waits", [
        (T, "        es.len() > 0 && es[0] == (Event::Wait { from }) && asks(advance(s, es[0]), es.skip(1), r)", "        es.len() > 0 && asks(advance(s, es[0]), es.skip(1), r)")], "in published"),
    ("the claim forgets that a reset is one", [
        (R, "        Op::Reset => got is Nothing && es.len() == 1 && es[0] is Reset,", "        Op::Reset => got is Nothing && es.len() == 1,")], "in published"),
    ("the claim forgets that two tunnels share no index", [
        (R, "    &&& forall|k: int| 0 <= k <= ops.len() ==> all_apart(#[trigger] t.states[k])\n}", "}")], "in published"),
    ("the claim forgets that a call leaves the other tunnels alone", [
        (R, "    &&& t.states[k + 1] == t.states[k].update(j as int, run(s, t.did[k]))\n", "    &&& t.states[k + 1][j as int] == run(s, t.did[k])\n")], "in published"),
    ("the claim forgets what went out", [
        (R, "    &&& j.input@@ == ins(seq![opened] + es) && j.output@@ == outs(advance(initial(), opened), es)\n", "    &&& j.input@@ == ins(seq![opened] + es)\n")], "in published"),
    ("the claim forgets who the tunnel is for", [
        (R, "        &&& id == (Identity { secret: x.secret@, public: public_of(x.secret@), peer: x.peer@, psk: match x.psk { Some(k) => k@, None => zeros(32) } })\n", "")], "in published"),
    ("the claim speaks of the last state only", [
        (P + "published.rs", "pub proof fn slots_fixed", "#[verifier::spinoff_prover]\npub proof fn slots_fixed"),
        (E, "    forall|i: int| 0 <= i < trace_of::<T>(l).len() ==> holds(#[trigger] trace_of::<T>(l)[i])", "    holds(trace_of::<T>(l).last())")], "in published"),
    ("the host promises that every message opens", [
        (P + "host.rs", "    fn open(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>)\n        ensures match p {", "    fn open(key: &[u8; 32], nonce: [u8; 12], data: &[u8], aad: &[u8]) -> (p: Option<Vec<u8>>)\n        ensures p is Some, match p {")], "whole"),
    ("the host promises that the clock moves", [
        (P + "host.rs", "            old(self).clock() <= t, self.clock() == t, t < horizon(), self.looks()", "            old(self).clock() < t, self.clock() == t, t < horizon(), self.looks()")], "whole"),
    ("the host promises an index that is free", [
        (P + "host.rs", "        requires used@.len() >= 0x1_0000_0000,\n", "")], "in contracts"),
    ("a tunnel asks its caller for more: a session before anything is taken", [
        (T, "        requires old(self).ready(*old(host)),\n        ensures\n            self.ready(*host), self.ran(*old(self), *old(host), *host), took(", "        requires old(self).ready(*old(host)), old(self).s().current is Some,\n        ensures\n            self.ready(*host), self.ran(*old(self), *old(host), *host), took(")], "whole"),
    ("a tunnel promises less: a refusal does not say why", [
        (T, "            Some(y) => r matches Err(e) && why(e) == Some(y) && *self == old && only_looked(h0", "            Some(y) => r is Err && *self == old && only_looked(h0"),
        wrong_ports.RESPONSE_HINT], "whole"),
    # ---- the model ----
    ("the model sends without a limit", [
        (M + "state.rs", "&& s.sessions[i].confirmed && s.sessions[i].sent < message_limit()", "&& s.sessions[i].confirmed")], "whole"),
    ("the model does not keep that data confirms a session", [
        (M + "state.rs", "next: if c >= x.next { c + 1 } else { x.next }, confirmed: true, ..x }", "next: if c >= x.next { c + 1 } else { x.next }, ..x }")], "whole"),
    ("the model takes a counter twice", [
        (M + "state.rs", "    else if x.got.contains(m.counter as nat) { Err(Why::Repeated) }\n", "")], "whole"),
    ("the model takes a timestamp again", [
        (M + "messages.rs", "if number(t) <= latest { Err(Why::Replayed) }", "if number(t) < latest { Err(Why::Replayed) }")], "whole"),
    ("the model keeps old sessions", [
        (T, "Wire::Response(p@), r),\n    {\n", "Wire::Response(p@), r),\n    {\n" + HIDES),
        (M + "state.rs", "    let t = drop_old(State { seen: reading, ..s }, elapsed(reading, s.zero, s.clock));", "    let t = State { clock: elapsed(reading, s.zero, s.clock), seen: reading, ..s };")], "whole"),
    ("the model gives one index to two things", [
        (M + "state.rs", "            && !s.sessions.contains_key(index) && !without(s.pending, lost).contains_key(index) && may_go(s, gone),", "            && may_go(s, gone),")], "whole"),
    ("the model lets the clock go back", [
        (M + "state.rs", "    &&& reading_of(e) matches Some(r) ==> r >= s.seen\n", "")], "whole"),
    # ---- the theorems the claim rests on ----
    ("the log is not shown to be a behavior", [(E, "    theorem_log_refines::<T>(l, ());\n", "")], None),
    ("the safety of the model is not used", [(E, "    theorem_wireguard_safe(trace_of::<T>(l));\n", "")], None),
]


CASES += [
    # ---- where an index comes from, whose lock it is, what the wall clock said ----
    ("an index goes out with no number of the generator behind it", [
        (P + "index_table.rs", "                    page.update(g.book.borrow_mut(), more);\n", "")], None),
    ("the table passes over a number that is free", [
        (P + "index_table.rs", "            if g.used.insert(idx) {\n", "            if idx % 16 != 0 && g.used.insert(idx) {\n")], None),
    ("the table has the number of an index at another place", [
        (P + "index_table.rs", "let more = page.value().push((numbers.len(), idx));", "let more = page.value().push((numbers.len() + 1, idx));")], None),
    ("the number behind an index is another one", [
        (T, "        let ghost e = Event::Respond { m, index: packet.sender_idx,", "        let ghost e = Event::Respond { m, index: packet.receiver_idx,")], None),
    ("the driver does not ask the table's book for a tunnel's page", [
        (R, "        proof { x.journal.page.borrow().agree(g.book.borrow()); }\n", "")], None),
    ("the driver does not make the call that sets the keepalive", [
        (R, "            t.set_persistent_keepalive(s);\n", "")], None),
    ("the driver opens a tunnel with the page of the last one", [
        (R, "        let tracked page = pages.split_points_to(i as int);\n", "        let tracked page = pages.split_points_to(n - 1);\n")], None),
    ("the driver reads the table before it has the generator's last word", [
        (R, "    let ghost d = Draws { dice: g.rng, places:", "    let ghost d = Draws { dice: arbitrary(), places:")], None),
    ("free_index leaves the table's lock taken", [
        (P + "index_table.rs", "        proof { g.tokens.borrow_mut().delete_singleton(token.get()); }\n        lock.unlock(g, Tracked(turn));\n", "        proof { g.tokens.borrow_mut().delete_singleton(token.get()); }\n")], None),
    ("the wall clock is read twice for one tunnel", [
        (H, "            duration_at_start: host.system_time(),\n", "            duration_at_start: { let _ = host.system_time(); host.system_time() },\n")], None),
]


def ends(name, file, old, after=False):
    """`assert(false)` at the end of `name`: before the text `old`, or after it."""
    return (f"assert(false) at the end of {name}", [(file, old, old + FALSE if after else FALSE + old)], None)


CASES += [
    ends("IndexTable::next_id", P + "index_table.rs", "        rng.next_u32()\n"),
    ends("index history: read_back", P + "published.rs", "    lock.unlock(g, Tracked(&mut turn));\n", True),
    ("assert(false) at the end of index history: history_fixed", [
        (P + "published.rs", "        assert(d.places[p][i] < d.dice.rolled().len());\n    }\n",
         "        assert(d.places[p][i] < d.dice.rolled().len());\n    }\n    assert(false);\n")], None),
    ends("IndexTable::from_rng", P + "index_table.rs", "        (IndexTable(Arc::new(Mutex::new(t, Ghost(id)))), Tracked(all), Tracked(receipt))\n"),
    ends("IndexTable::clone", P + "index_table.rs", "        Self(Arc::clone(&self.0))\n"),
    ends("Index::value", P + "index_table.rs", "        self.value\n"),
    ends("PresharedKey::new", P + "psk.rs", "        PresharedKey(bytes)\n"),
    ends("PresharedKey::as_bytes", P + "psk.rs", "        &self.0\n"),
    ends("TimerParams::default", I, "        TimerParams {\n            keepalive_timeout: RangeInclusive { start: KEEPALIVE_TIMEOUT, end: KEEPALIVE_TIMEOUT },\n"),
    # Capture the result of the entire match before asserting, in addition to the individual arms below.
    ("assert(false) at the end of call", [
        (R, "    match op {\n        Op::Incoming(m) => Got::Handled(", "    let result = match op {\n        Op::Incoming(m) => Got::Handled("),
        (R, "    }\n}\n\n/// Every tunnel is ready,", "    };\n    proof { assert(false); }\n    result\n}\n\n/// Every tunnel is ready,")], None),
    ("assert(false) at the end of Tunn::next_queued_packet", [
        (T, "        match self.dequeue_packet() {", "        let result = match self.dequeue_packet() {"),
        (T, "        }\n    }\n\n    /// Push packet to the back", "        };\n" + FALSE + "        result\n    }\n\n    /// Push packet to the back")], None),
    ("assert(false) at the end of Tunn::time_since_last_handshake, both results", [
        (I, "        if self.sessions[current_session % N_SESSIONS].is_some() {", "        let result = if self.sessions[current_session % N_SESSIONS].is_some() {"),
        (I, "        }\n    }\n\n    /// Whether the current session exists", "        };\n" + FALSE + "        result\n    }\n\n    /// Whether the current session exists")], None),
    ends("Tunn::encapsulate_with_session, no session", T, "            Err(packet)\n        }\n    }\n\n    /// Process an incoming"),
    ends("Tunn::encapsulate_with_session, refused", T, "                    return Err(p);\n"),
    ends("Tunn::decapsulate_with_session, no session", T, "                return Err(WireGuardError::NoCurrentSession);\n"),
    ends("Tunn::decapsulate_with_session, refused", T, "                    return Err(e);\n"),
    ends("Tunn::format_handshake_initiation, already pending", T, "            return None;\n        }\n\n        if self.handshake.is_expired()"),
    ends("Tunn::update_timers, keepalive", I, "            return r;\n        }\n\n        proof {\n            did_nothing(self.journal);"),
    ends("Tunn::update_timers, sessions expired", I, "                return Err(WireGuardError::ConnectionExpired);\n            }\n\n            if let Some(time_init_sent)"),
    ends("Tunn::update_timers, retries expired", I, "                    return Err(WireGuardError::ConnectionExpired);\n                }\n\n                if time_init_sent.elapsed"),
    ("assert(false) at the end of parse_handshake_anon, refused", [
        (H, "    aead_chacha20_open::<H, 32>(\n        &mut peer_static_public,",
         "    if let Err(error) = aead_chacha20_open::<H, 32>(\n        &mut peer_static_public,"),
        (H, "    )?;\n\n    Ok(HalfHandshake {", "    ) { proof { assert(false); } return Err(error); }\n\n    Ok(HalfHandshake {")], None),
    ("a clock-only timer update moves a pending attempt's send time", [
        (P + "published.rs", "} // verus!", """
proof fn redated<R: Rng, H: Host>(a: Tunn<R>, b: Tunn<R>, h0: H, h1: H, n: u128, r: Result<Option<WgKind>, WireGuardError>)
    requires
        a.ready(h0), b.ready(h1), b.ran(a, h0, h1), timers_ran(a.s(), b.done(a), r), b.stays(a),
        b.done(a).len() == 1, b.done(a)[0] is Clock, a.handshake.state is InitSent, b.handshake.state == a.handshake.state,
        a.handshake.state->InitSent_0.time_sent.t < n, n == h1.clock(), n < horizon(),
{
    let x = b.handshake.state->InitSent_0;
    let y = HandshakeInitSentState { time_sent: Instant { t: n }, ..x };
    let c = Tunn { handshake: Handshake { state: HandshakeState::InitSent(y), ..b.handshake }, ..b };
    assert(c.handshake.pending() == b.handshake.pending());
    assert(c.state() == b.state());
    assert(c.ready(h1) && c.stays(a) && timers_ran(a.s(), c.done(a), r));
    assert(c.ran(a, h0, h1));
}
} // verus!""")], None),
    ("the contract permits redating a current attempt without an initiation", [
        (H, "            &&& self.state is InitSent ==> self.state == old.state\n",
         "            &&& self.state is InitSent ==> self.state == old.state || self.state->InitSent_0.time_sent.t == now\n")], "in published"),
    ("the previous attempt may lose its original send time", [
        (H, "            &&& self.previous == old.state\n", "            &&& self.previous.sent() == old.state.sent()\n")], "in published"),
    ("ignore the horizon of an initiation's stamp reading", [
        (T, "    &&& forall|k: int| 0 <= k < es.len() ==> (#[trigger] es[k] is Initiate ==> es[k]->Initiate_reading < horizon())\n", "")], "in published"),
    ("an extra nested receive history", [(J, "        let tracked received = GHist::<Seq<Input>>::new(seq![]);",
        "        let tracked received = GHist::<Seq<Input>>::new(seq![]);\n        let tracked extra = GHist::<Seq<Input>>::new(seq![]);")], "gate"),
    ("an extra sent history", [(J, "        let tracked sent = GHist::<Msg>::new(seq![]);",
        "        let tracked sent = GHist::<Msg>::new(seq![]);\n        let tracked extra = GHist::<Msg>::new(seq![]);")], "gate"),
    ("an extra copy of the table book", [(P + "index_table.rs", "        let ghost id = Tokens { used: tokens.id(),",
        "        let tracked (extra, pages_copy) = GhostMapAuth::<int,\n            Seq<(nat, u32)>>::new(blank(pages));\n        let ghost id = Tokens { used: tokens.id(),")], "gate"),
    ends("theorem_exec_wg", E, "    r\n}\n"),
    ends("device", R, "    (v, gots, Ghost(t), d, table, Tracked(receipt))\n"),
    ends("behind", R, "    Ghost(d)\n"),
    ends("turn", R, "    (got, Ghost(t))\n"),
    ends("open_all", R, "    (v, Ghost(t))\n"),
    ends("open_one", R, "    (tunn, Ghost(u))\n"),
    ends("make_all", R, "    (gots, Ghost(t))\n"),
    ends("part_all", R, "        part(x, &v[m]);\n    }\n", True),
    ("assert(false) at the end of opened_more", [(R, "            assert(t.states[0][j] == advance(initial(), t.opened[j]));\n        }\n    }\n", "            assert(t.states[0][j] == advance(initial(), t.opened[j]));\n        }\n    }\n    assert(false);\n")], None),
    ("assert(false) at the end of chosen_more", [(R, "        assert(v0[k].settings() == chosen(setups[k], ops.take(i), k));\n    }\n", "        assert(v0[k].settings() == chosen(setups[k], ops.take(i), k));\n    }\n    assert(false);\n")], None),
    ("assert(false) at the end of call, a message", [
        (R, "Op::Incoming(m) => Got::Handled(t.handle_incoming_packet(m, host)),", "Op::Incoming(m) => {\n            let r = t.handle_incoming_packet(m, host);\n            proof { assert(false); }\n            Got::Handled(r)\n        }")], None),
    ends("Tunn::new_with_rng", T, "            nothing_kept(t.timers, t.journal.events());\n        }\n", True),
    ends("Tunn::reset", T, "    }\n\n    /// Update the private key and clear existing sessions."),
    ends("Tunn::set_static_private", T, "    }\n\n    /// `for s in &mut self.sessions"),
    ends("Tunn::set_preshared_key", T, "            fed_one(e, *host, *host);\n            assert(self.s() =~= self.state());\n            self.noted(*old(self), e, 0, 0);\n        }\n", True),
    ("assert(false) at the end of Tunn::handle_outgoing_packet", [(T, "        let packet = pad_to_x16(packet, tun_mtu);\n        self.dangerously_handle_outgoing_packet(packet, Ghost(from), host)\n",
      "        hide(Tunn::ok);\n        hide(Journal::did);\n        hide(inv);\n        hide(sent_or_waits);\n        let packet = pad_to_x16(packet, tun_mtu);\n        let r = self.dangerously_handle_outgoing_packet(packet, Ghost(from), host);\n        proof { assert(false); }\n        r\n")], None),
    ends("Tunn::dangerously_handle_outgoing_packet, sent", T, "                Some(WgKind::Data(encapsulated_packet))\n"),
    ("assert(false) at the end of Tunn::dangerously_handle_outgoing_packet, waiting", [
        QUEUE_HINTS, (T, QUEUE_RETURN, FALSE + QUEUE_REVEAL)], None),
    ends("Tunn::encapsulate_with_session", T, "                self.noted(t0, e, n, 0);\n            }\n", True),
    ("assert(false) at the end of Tunn::handle_incoming_packet, taken", [(T, "            Ok(r) => r,\n", "            Ok(r) => { assert(false); r }\n"),
        (T, "        let ghost (w, h0) = (packet@, *host);\n        let r = match packet {\n", HIDES + "        let ghost (w, h0) = (packet@, *host);\n        let r = match packet {\n")], None),
    ends("Tunn::handle_incoming_packet, refused", T, "                TunnResult::Err(e)\n"),
    ends("Tunn::handle_handshake_init", T, "        Ok(TunnResult::WriteToNetwork(WgKind::HandshakeResp(packet)))\n"),
    ends("Tunn::handle_handshake_response", T, "        Ok(TunnResult::WriteToNetwork(WgKind::Data(keepalive_packet))) // Send a keepalive as a response\n"),
    ends("Tunn::handle_cookie_reply", T, "        Ok(TunnResult::Done)\n"),
    ends("Tunn::handle_data", T, "        Ok(TunnResult::WriteToTunnel(decapsulated_packet))\n"),
    ("assert(false) at the end of Tunn::decapsulate_with_session", [
        (T, "        hide(Journal::numbered);\n        let ghost (t0, s0, m) =", "        hide(Journal::numbered);\n        hide(Journal::kept);\n        let ghost (t0, s0, m) ="),
        (T, "        Ok(decapsulated_packet)\n", FALSE + "        Ok(decapsulated_packet)\n")], None),
    ends("Tunn::format_handshake_initiation", T, "        Some(packet)\n"),
    ends("Tunn::next_queued_packet, none", T, "                proof { did_nothing(self.journal); fed_nothing(*host, *host); }\n                None\n"),
    ends("Tunn::update_timers, nothing due", I, "        Ok(None)\n    }\n\n    /// Get the time elapsed since the last successful handshake.\n"),
    ends("Tunn::update_timers, a handshake", I, "            return r;\n        }\n\n        if keepalive_required {"),
    ends("Tunn::update_timers, giving up", I, "                return Err(WireGuardError::ConnectionExpired);\n            }\n\n            // Clear cookie"),
    ends("Tunn::time_since_last_handshake", I, "            Some(duration_since_tun_start.saturating_sub(duration_since_session_established))\n"),
    ends("Tunn::has_active_session", I, "        self.sessions[current_session].is_some() && session_age < self.timers.rekey_after_time\n"),
    ends("Tunn::dangerously_set_timer_params", I, "        self.timers.dangerously_set_params(params);\n        proof {\n            self.ticked_ok(*old(self));\n            did_nothing(self.journal);\n        }\n", True),
    ends("Tunn::set_persistent_keepalive", I, "            self.timers.set(TimePersistentKeepalive, self.timers.get(TimeCurrent));\n        }\n        proof {\n            self.ticked_ok(*old(self));\n            did_nothing(self.journal);\n        }\n", True),
    ends("Tunn::timer_tick", I, "        self.timers.set(timer_name, time);\n", True),
    ends("Tunn::timer_tick_session_established", I, "        self.timers.rekey_after_time = self.sample_timer(self.timers.params.rekey_after_time);\n", True),
    ends("Tunn::clear_all", I, "        self.packet_queue.clear();\n\n        self.timers.clear(host);\n", True),
    ends("Timers::new", I, "        timers.dangerously_set_params(TimerParams::default());\n", True),
    ends("Timers::dangerously_set_params", I, "        self.params = params;\n", True),
    ends("Timers::clear", I, "        self.dangerously_set_params(self.params);\n", True),
    ends("Timers::set", I, "        self.timers[i] = d;\n", True),
    ends("Tunn::is_expired", T, "        self.handshake.is_expired()\n    }\n\n    /// Drop all sessions"),
    ends("Tunn::preshared_key", T, "        self.handshake.preshared_key()\n"),
    ends("Tunn::persistent_keepalive", I, "        match self.timers.persistent_keepalive {\n            Some(keepalive) => {\n"),
    ends("Tunn::timer_params", I, "        &self.timers.params\n"),
    ends("Tunn::sample_timer", I, "            // Avoid consuming randomness for fixed deadlines.\n"),
    ends("Tunn::drop_sessions", T, "            if let Some(s) = self.sessions[i].take() {\n                s.free(Tracked(self.turn.borrow_mut()));\n            }\n        }\n", True),
    ends("Tunn::stats", T, "        (time, tx_bytes, rx_bytes, rtt)\n"),
    ends("pad_to_x16", T, "    assert(packet@ =~= pad(p, tun_mtu as nat));\n", True),
    ends("parse_handshake_anon", H, "    Ok(HalfHandshake {\n"),
    ends("Handshake::receive_handshake_initialization", H, "        Ok(self.format_handshake_response(host, Ghost(packet@), Tracked(turn), Tracked(page)))\n"),
    ends("Handshake::receive_handshake_response", H, "        Ok(Session::new(\n            state.local_index,\n"),
    ends("Handshake::receive_cookie_reply", H, "        self.cookies.write_cookie = Some(cookie);\n        Ok(())\n"),
    ends("Handshake::format_handshake_initiation", H, "        (handshake, Ghost(reading))\n"),
    ends("Handshake::format_handshake_response", H, "        (resp, Session::new(local_index, peer_index, temp2, temp3))\n"),
    ends("Session::format_packet_data", S, "        Ok(WgData { header, encrypted_encapsulated_packet_and_tag: sealed })\n"),
    ends("Session::receive_packet_data", S, "        Ok(packet)\n"),
    ends("ReceivingKeyCounterValidator::mark_did_receive", S, "        self.set_bit(counter);\n        self.next = counter + 1;\n", True),
    ("assert(false) at the end of IndexTable::new_index", [
        (P + "index_table.rs", "                return Index {\n", FALSE + "                return Index {\n"),
        *wrong_ports.INDEX_HINTS], None),
    ends("IndexTable::in_use", P + "index_table.rs", "        proof { if let Some(x) = held { x.agree(g.tokens.borrow()); } }\n        lock.unlock(g, Tracked(turn));\n        proof { Turn::two(*turn, *old(turn)); }\n", True),
    ends("Journal::act_with", J, "            assert(indexes(self.events()) =~= indexes(old(self).events()).push(self.page@.value().last().1));\n        }\n", True),
    ("assert(false) at the end of one_drawn", [(J, "    assert forall|i: int| 0 <= i < p.len() implies #[trigger] q[i] == p[i] by { assert(q.drop_last()[i] == q[i]); }\n",
      "    assert forall|i: int| 0 <= i < p.len() implies #[trigger] q[i] == p[i] by { assert(q.drop_last()[i] == q[i]); }\n    assert(false);\n")], None),
    ("assert(false) at the end of number_passed", [(P + "index_table.rs", "by { still_taken(b, b, a.len(), c.len(), w); }\n", "by { still_taken(b, b, a.len(), c.len(), w); }\n    assert(false);\n")], None),
    ("assert(false) at the end of number_taken", [(P + "index_table.rs", "by { if w != v { still_taken(b, d, a.len(), c.len(), w); } }\n", "by { if w != v { still_taken(b, d, a.len(), c.len(), w); } }\n    assert(false);\n")], None),
    ("assert(false) at the end of drawn", [(R, "        assert(d.places[j][i] == b[j][i].0 && d.places[j][l] == b[j][l].0);\n    }\n", "        assert(d.places[j][i] == b[j][i].0 && d.places[j][l] == b[j][l].0);\n    }\n    assert(false);\n")], None),
]

CASES += wrong_ports.CASES

# F1. Test the original allocation against the slot guarantees, then against
# the remaining counter guarantee. The alternative must verify in full.
SLOT_PIN = """        let slot = self.session_counter % N_SESSIONS;
        self.session_counter = self.session_counter.wrapping_add(1);
"""
SLOT_PORT = """        let mut slot = self.session_counter % N_SESSIONS;
        self.session_counter = self.session_counter.wrapping_add(1);
        if slot == self.current % N_SESSIONS {
            slot = self.session_counter % N_SESSIONS;
            self.session_counter = self.session_counter.wrapping_add(1);
        }
"""
SLOT_ALTERNATIVE = """        let mut next = self.session_counter;
        if next % N_SESSIONS == self.current % N_SESSIONS {
            next = next.wrapping_add(1);
        }
        self.session_counter = next.wrapping_add(1);
        next % N_SESSIONS
"""
CASES += [
    ("F1: upstream's choice of the slot, as at the pin", [(T, SLOT_PORT, SLOT_PIN)], None),
    ("F1: upstream's choice with the slot guarantee weakened", [
        (T, " slot < 8, slot != old(self).current as int % 8,\n            slot == ring::slot_after(old(self).session_counter as int % 8, old(self).current as int % 8),",
         " slot < 8,\n            slot == old(self).session_counter as int % 8,"),
        (T, SLOT_PORT, SLOT_PIN)], None),
    ("F1, fixed in another way: step over the slot first, then take it", [
        (T, SLOT_PORT + "        slot\n", SLOT_ALTERNATIVE)], "ok"),
]
