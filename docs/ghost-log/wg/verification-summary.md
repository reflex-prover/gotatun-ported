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

## Reproduction and results

The [logs](evidence/) record case `8d650d7758315fbea18df1212d184597b36c773b` on 2026-12-29 UTC
with Verus 0.2026.12.27.fb52791 (release, Linux x86-64) and Rust 1.100.1.
The logs replace machine paths with `WORK` and `TMP` and omit the host name.
The ReFlex headers identify the framework and scripts by the SHA-256 digest of
`git ls-tree -r HEAD -- src/protocol scripts` from the surrounding checkout.
This keeps the identifier independent of the local branch history.

Set `VERUS_BIN` to that release. Run the first five commands from the case checkout
and the last from the surrounding ReFlex checkout.

| Command | Result | Exit | Wall time |
|---|---|---:|---:|
| `bash scripts/wg/check.sh` | [681 verified, 0 errors](evidence/check.log) in the whole case harness | 0 | 70s |
| `python3 -B -u scripts/wg/negative_controls.py --jobs 12 --evidence negative-controls.txt` | [492 rejected, 1 accepted](evidence/controls.log) with the [expected diagnostics](evidence/negative-controls.txt) | 0 | 3368s |
| `bash scripts/wg/diff.sh` | [4,046,787 tunnel calls](evidence/diff.log) in 20,000 random runs, plus paired and direct tests | 0 | 145s |
| `bash scripts/wg/port_diff.sh` | [545 raw hunks](evidence/port_diff.log), 37 functions equal after normalization, 60 adapted, 47 port-only, 23 omitted | 0 | 1s |
| `bash scripts/wg/recovery.sh` | [13 recovery groups and F1](evidence/recovery.log) on unmodified upstream | 0 | 0s |
| `env -u CARGO_TARGET_DIR scripts/ci_local.sh lint` | [ReFlex lint passed](evidence/ci_lint.log) | 0 | 48s |

The [audit surface](audit-surface.md) has 369 items, 101 roots, 32 entry points and 21 host-trait methods.
The step checker covered 12 steps. The other checks classified 21 state fields and 11 ghost fields and counted
18 calls at I/O crossings. The combined and specification manifests both count the same eight uninterpreted
functions. No trusted bodies were added to the port.

**Controls.** Of 493 controls, Verus rejected 468 mutations, 171 with the whole harness and 297 with a targeted module.
It accepted the alternative F1 fix on the whole harness. The text gate rejected 24.
There were 113 `assert(false)` checks. All 139 reviewed wrong ports are included.
Every listed entry has an exit probe. The runner checks the exact primary diagnostic locations,
messages, multiplicities and source lines in the mutated copies. Some controls hide unrelated
definitions locally so Verus can diagnose the intended error at the default resource limit.
A resource limit, even alongside the expected error, fails the run.
A clock-only update with a redated attempt
fails at `assert(c.ran(a, h0, h1))`. The text gates check five handle sites and seven token sites,
including the history receipt authority and the independent caller’s lock token.
Seven controls cover the device trace, including the three changes that passed the earlier
contracts in the third independent check. The first scopes the reviewer's proof to its
view and validity assertions so Verus can diagnose the refusal postcondition at default limits.
Three further controls cover the opening settings. One substitutes a false opening keepalive
before a setter overwrites it, and two remove the equality at successive boundaries.
Eight more remove or change conjuncts in the definitions of logging, numbering, growth,
validity, opening and draw accounting. Each must fail at its corresponding body equation.
The 16 index history controls include a real extra draw omitted from the report on an idle
run. Verus rejects it at both the table origin and receipt equalities. Eight controls
remove guarantees from the driver or public theorem. Four check the observation update,
agreement, page projection and lock invariant. Two false assertions test the caller
proofs and one text check rejects an extra receipt authority.
The four reviews initially accepted 15 of 39, 14 of 35, 4 of 32 and 7 of 33. See the [changes](spec-changes.md)
for what was fixed and which checks rely on trusted text. The two F1 rejections test the
original slot choice with and without the port's noncurrent-slot guarantee. The second
fails on the remaining counter guarantee. The runner matched 708 primary diagnostics in all.

**Random differential runs.** The [breakdown by entry point](evidence/diff.log) counts one compared operation
when the four combinations of upstream and port agree on the tunnel entry and visible reply. The 11 entries
total 4,046,787 operations. The previous figure of 4,145,124 included 98,337 host-only replies
(66,127 cookies, 31,037 InvalidMac and 1,173 InvalidPacket). There were also 394 drops.
The test separately compared 3,345,308 bundles of query results and 20,423,341 index lookups.
When upstream can use the current slot but the port has put the session elsewhere,
the test skips outgoing, raw, queued and timer calls and omits the query bundle.
Index lookups are still compared. A collision with an occupied current slot can also
change index ownership, so comparison stops before counting that step. These F1
exclusions skipped 644,596 calls, omitted the query bundle after 799,816 replies
and ended 9 runs early.
Random ephemeral keys differ, so the test checks visible fields and interoperability using
corresponding messages. Runtime checks cover selected host lengths and ranges, without checking
the full ghost history or progress assumptions.

**Additional differential tests.** Both sides run the same [13 recovery schedules](recovery-paths.md)
and assertions. The paired comparison excludes only `time_since_last_handshake` and
`has_active_session` on 38 steps affected by F1 and compares every operation reply.
[Recovery](recovery-paths.md#f1-on-upstream-alone) also checks the early send and slot
replacement in F1 on upstream alone. R3 offers 300 packets and drains 256. The direct tests include parser success and
refusal, decapsulation at the receive limit, padded accounting, PSK and timer methods, index operations
and a driver run with four live indices on one shared table. The receive probe just below the limit
reaches opening with an invalid tag. The probes at and above the limit are rejected before opening.
Upstream's public API cannot set the send counter, so the send limit has no paired boundary test.
The T7 probes continue past the supported owner lifetime. After dropping a standalone
index and one of two returned tunnels, upstream releases three reservations and the
port retains all three. Both still report the two indices of the surviving tunnel.
The tests require these differences explicitly. They are separate from live comparisons.
The [port ledger](port-audit.md) records changes to declarations, bodies and omitted code.
