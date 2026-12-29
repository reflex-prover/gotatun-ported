# GotaTun: findings

We found no public report of F1 in either project. We sent nothing to either project.
Mullvad [requires a human behind every submission](https://github.com/mullvad/gotatun/blob/main/CONTRIBUTING.md#ai-assisted-contributions)
who understands it and can answer questions.

Pin: 5cd41ce4 (2026-12-08, release 0.11.0).

| Finding | Upstream behavior | Port change | Clause | Reference |
|---|---|---|---|---|
| F1 | `gotatun-noise/src/lib.rs:365–368` at `5cd41ce4` can select the current slot for an unconfirmed responder session, allowing transport sends before key confirmation. The crate is unchanged at `45e82395`, the newest head we checked. | `next_session_slot` skips the current slot, even when empty. | [4](property-map.md) | not reported |

Both `current` and `session_counter` start at zero (lines 150–151). On an accepted initiation,
`handle_handshake_init` stores the new session at `session_counter % 8` (294–295, 366, 376).
When that slot is current, `encapsulate_with_session` uses the new keys immediately (253–257).
The [witness](../../../scripts/wg/recovery.rs) saw data at counter zero before the initiator
received the response. With a confirmed session, seven further initiations whose responses
went undelivered left sends on the old session. The eighth replaced it and sends resumed at
counter zero. Someone outside the tunnel can trigger this, so a reader might consider it a
security bug. We classify it as ordinary because the known harm is lost traffic. The data stays
encrypted and we found no way to read or forge it. For a replay of a previously accepted
initiation, the responder must first restart and lose its record of accepted timestamps.
If it then accepts the old initiation and the peer no longer has the matching handshake state,
the responder can send packets the peer cannot decrypt instead of starting a fresh handshake.
This is a consequence of the slot rule. The witnesses exercised the libraries in one process,
without a restart or replay test for F1. None ran against a running VPN. In boringtun at
`6dcc889a`, `boringtun/src/noise/mod.rs:331–332` uses `local_index % 8`. With no intervening
send requests, the first send after eight initiations without confirmation returned transport
data. Requesting a send after each initiation instead returned handshake initiations in all
nine rounds.

## The row's first lead: boringtun has no limit on the send counter

GotaTun descends from Cloudflare's [boringtun](https://github.com/cloudflare/boringtun). At its head, 6dcc889a (2026-06-15),
`Session::format_packet_data` (`boringtun/src/noise/session.rs:196`) takes the next counter without comparing it with Reject-After-Messages, and
`receive_packet_data` does not compare either.

- **Test:** [boringtun-send-limit.patch](evidence/boringtun-send-limit.patch) adds a unit test that sets the counter, as GotaTun's own tests do. A packet with the
  counter 2^64 - 2^13 - 1 is sent and taken. After 2^64 packets the counter is 0 again under the same key, so a nonce is used twice.
- **In practice** nobody sends 2^64 packets within the 180 seconds of a session. It is a departure from section 6.1, not an attack.
- **Known:** boringtun issue [#64](https://github.com/cloudflare/boringtun/issues/64) (2019, open) and pull request
  [#478](https://github.com/cloudflare/boringtun/pull/478) (2026-05-07, open).
- **GotaTun** has the limit since [e4360e78](https://github.com/mullvad/gotatun/commit/e4360e78) (2026-06-17). Two controls put earlier versions of its code back:
  that one, and the 32-bit counter that [f20a1a3a](https://github.com/mullvad/gotatun/commit/f20a1a3a) replaced. Verus rejects both.
