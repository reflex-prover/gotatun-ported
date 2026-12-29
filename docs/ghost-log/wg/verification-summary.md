# GotaTun verification results

[The executable theorem](../../../src/ports/wg/exec_bridge.rs) creates tunnels on one receiver index table and runs calls in the
order supplied by the caller. Each call must name a tunnel that exists, and only `Op::Outgoing` has the 65,535-octet bound.
The [host contract](host-contract.md) gives the other assumptions on clocks, randomness, locking and message processing.

## What the theorem establishes

- `theorem_log_refines` establishes that each tunnel's closed log describes a behavior of the [model](spec.md).
  `theorem_wireguard_safe` gives `always_safe` at every state in the trace.
  The responder confirmation guarantee (clause 4) applies to the port with [F1](findings.md) corrected.
  The [property map](property-map.md) traces each clause to its proof. **Clause 3b remains unproved.**
  A repeated clock reading permits equal timestamps on outgoing initiations.
- `opened_right` ties the starting time to the wall clock reading for each tunnel.
  `logged` relates the journal to the actions and I/O of that tunnel.
  `run_right` ties every call to its inputs, actions and result, preserves other tunnels and
  keeps live indices disjoint across tunnels at each call boundary. The theorem also gives
  `states[k].len() == setups.len()` at every such boundary, including the last.
- `draws_right` assigns each receiver index allocation a distinct position in the generator history,
  in order for each tunnel. Each skipped draw repeats an earlier allocated value.
  The returned table has the input generator's prefix and one page per setup. All tunnels share
  its ID and the positions match their journal pages. The caller reopens the table in `read_back`.
  Using the receipt and the pages, `history_fixed` proves the reported history equals the
  locked generator's full sequence, including any tail.
- Each opening row entry has the settings from `chosen` on the empty sequence. Each
  `concrete_step` applies `tuned` to the target and preserves the other entries. The final
  state of each tunnel satisfies `ready` and has the last settings the caller chose (`chosen`).
  The [coupling](coupling.md) explains the 17 code fields and four replay fields, including the
  connection between replayed sessions and the concrete slots.
- `offered_fixed` proves that every generated time fits the encoding at every device call boundary.
  `concrete_run` relates the concrete tunnels to these boundaries. Every call preserves other
  tunnels and a refusal changes only the target journal. The concrete rows preserve retained
  send times across slots. The round-trip measurement starts at None, uses the matched attempt's
  original reading on Complete and stays unchanged otherwise.

[The body equations](../../../src/ports/wg/definitions.rs) check the port definitions
without premises. The [lock module](../../../src/ports/wg/lock.rs) checks its private views.
Together these cover 155 definitions, 12 adapter observations and three closed lock views.
The other port items in the audit are 12 abstract trait declarations and two generated
projections. [The published lemmas](../../../src/ports/wg/published.rs) check the theorem
as a caller and derive field and history guarantees.
[Contract checks](../../../src/ports/wg/contracts.rs) restate the public entry points and host contracts.
[The text gate](gate.md) also checks the public surface, lock implementation and allowed attributes.
These checks do not establish network progress, cryptographic security, timely retries, renewal or delivery.
Session age uses the last timer update. The 90-second retry budget is `source: code`. A new explicit
send while trying retains the old start time despite the reset in §6.4.
See [assumptions and omissions](spec.md#assumptions-and-omissions).
