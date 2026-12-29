# GotaTun: WireGuard's session layer

- **Implementation:** GotaTun, commit `5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee` (2026-12-08, release 0.11.0).
- **Component:** the crate `gotatun-noise`: `lib.rs` (`Tunn`), `handshake.rs`, `session.rs`, `timers.rs`, `index_table.rs`, `psk.rs` and
  `errors.rs`. The rate limiter is not ported.
- **Entry points:** `Tunn`'s: `handle_incoming_packet`, `handle_outgoing_packet`, `encapsulate_with_session`, `decapsulate_with_session`,
  `get_queued_packets` (one step of it), `update_timers`, `format_handshake_initiation`, `reset`, `set_static_private`, `set_preshared_key`,
  the settings and the readers. The [entry list](audit-surface.md) also includes `parse_handshake_anon`, the table and index methods and the PSK methods.
- **Host:** GotaTun's device: sockets, the TUN interface, the rate limiter, the codec of the messages, the clocks, the random source and the
  cryptographic functions. See the [host contract](host-contract.md).
- **Specification:** [spec.md](spec.md). Not reviewed by a person.
- [The property map](property-map.md) gives the claim for `theorem_exec_wg`. It covers any number of tunnels on one device,
  any sequence of the 11 driver operations and arbitrary decoded messages under the host contract.
  The driver returns the shared table and a tracked receipt for its full generator history.
  The [caller proof](../../../src/ports/wg/published.rs) checks it under the lock.
  Direct utilities have individual contracts. Strict increase of sent timestamps remains unproved (3b).
  The trace covers a fixed set of tunnels through return. External destruction leaves stale
  entries in a surviving port table, unlike upstream ([T7](port-audit.md)).
- **Results and checks:** [verification-summary.md](verification-summary.md), [gate.md](gate.md).
- [F1](findings.md) lets a responder send before key confirmation. The [upstream witness](recovery-paths.md#f1-on-upstream-alone) checks both first use and replacement. The proof covers the corrected port.
