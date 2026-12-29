The specification has not been reviewed by a person.

# GotaTun WireGuard session layer

**Clause 3b remains unproved.** It requires strictly increasing timestamps on
outgoing initiations. Two clock readings can be equal. The port proves that outgoing timestamps
never decrease. It proves strict increase for timestamps the tunnel accepts from its peer.

## Claim

Verus accepts the corrected port of [gotatun-noise at 5cd41ce4](https://github.com/mullvad/gotatun/tree/5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee/gotatun-noise)
with fix F1. Under the [host contract](docs/ghost-log/wg/host-contract.md), Verus rejected 468 mutations
and accepted an alternative fix. The text checks in `gates.py` rejected 24 more.
The [verification summary](docs/ghost-log/wg/verification-summary.md) describes the proof and its limits.

Verus 0.2026.12.27.fb52791 verified 681 obligations with zero errors in the whole harness.
In 20,000 random runs the port and upstream agreed on 4,046,787 tunnel calls. The host alone
handled 98,337 replies and 394 drops. The F1 exclusions skipped 644,596 calls and ended 9 runs
early. Separate paired checks exercised [all 13 recovery groups](docs/ghost-log/wg/recovery-paths.md),
the anonymous parser, direct decapsulation and two tunnels sharing one table. The paired checks
excluded two query fields on 38 steps. All operation replies were compared in those checks.
The [F1 witness](scripts/wg/recovery.rs) checks two additional cases on upstream alone.

[`theorem_exec_wg`](src/ports/wg/exec_bridge.rs) runs any number of tunnels sharing one receiver index table.
Every call names an existing tunnel. Only `Op::Outgoing` has the 65,535-octet bound.
For arbitrary such call sequences and decoded messages, the [property map](docs/ghost-log/wg/property-map.md)
identifies the following guarantees.

- Each log is a behavior of the [WireGuard model](docs/ghost-log/wg/spec.md).
  The log records the inputs and outputs of its actions once, in order. Each call gives the result
  specified for its inputs. A refused decoded message leaves the tunnel's executable fields unchanged.
  The ghost trace records the vector of concrete tunnels after opening and after every call.
  `concrete_run` ties these vectors to the model states and the returned tunnels. A call
  preserves every other tunnel. Only the journal may change on refusal.
- In each session, the sliding window accepts a receive counter at most once. Send counters
  strictly increase. Both transmitted and accepted counters stay below Reject-After-Messages.
  The stored next send counter can reach the limit. Sessions need not have distinct key bytes.
- Initiations use the TAI64N seconds label `2^62 + 10 + t`. The timestamp guarantees above
  apply within a tunnel instance. Setups sharing a peer key have separate histories.
- The responder sends transport data only after key confirmation. In this model confirmation
  means that the tunnel accepted transport data opened under the session keys.
- At each call boundary the state row contains one entry per setup. No live receiver index
  identifies two attempts or sessions, including across tunnels.
  The returned table starts with the input generator history. Each tunnel has that table ID
  and its own numbered journal page. The reported positions equal those on the pages.
  The tracked receipt binds the entire reported history to the generator under the lock,
  including any draws after the last allocation. Each allocation uses a distinct generator
  position, in order within each tunnel. A skipped draw repeats
  an earlier allocation's value. A later draw may reuse a released value.
  Draw order across tunnels and the exact timing of draws are outside the claim.
- A new attempt takes the final clock reading on the call that sent it. A retained attempt keeps
  its time across slot changes. The round-trip measurement starts at None. A successful response
  measures whole milliseconds from the matching attempt, retaining the low 32 bits. Other calls
  preserve it. `device_call_fixed` gives these guarantees at any step of the run.
  Each boundary satisfies `ready`, which bounds the times and session search position
  and constrains the octet counts. The initial settings are the setup keepalive and
  preshared key with the default timer parameters. Each step applies the caller's
  settings update to the target, and the final settings equal the last choices.
  [The coupling](docs/ghost-log/wg/coupling.md) lists the field relations.

## Controls and reviews

[controls.py](scripts/wg/controls.py) and [wrong_ports.py](scripts/wg/wrong_ports.py) name the
493 changes. [expected.json](scripts/wg/expected.json) specifies the required outcomes. The controls
cover missing, wrong and duplicated records, guards, call results, host contracts, changes to code
and views together, removal of theorem calls and 113 insertions of `assert(false)`.
These include three controls for F1. Verus rejects the upstream slot choice with the port's
contract and with the slot guarantee weakened. The alternative implementation skips the
current slot before advancing the counter and verifies with the original contract.

| Review | Wrong ports | Initially accepted by Verus |
|---|---:|---:|
| 1 | 39 | 15 |
| 2 | 35 | 14 |
| 3 | 32 | 4 |
| 4 | 33 | 7 |

All 139 review cases are controls. The [change record](docs/ghost-log/wg/spec-changes.md)
explains each response. In round 4, Verus now rejects z01, z02 and z07. The text checks reject
z03 through z06. In particular, lock release and termination rely on the checked lock source,
the exclusion of unchecked loops and host progress assumptions. The theorem alone cannot
establish these. Each of the four rounds found gaps. An independent acceptance check found
that the public theorem omitted the width of each row, so a caller could not use the
separation guarantee for two returned tunnels. A new control removes this width guarantee.
The check also prompted updates to the differential tests, claims and
[port ledger](docs/ghost-log/wg/port-audit.md), which now records 545 raw hunks.

The second check found that a timer call could satisfy the earlier contract
after changing a retained send time. The revised contract and the caller
lemmas reject this change, including on a clock-only update. The checks
now cover all 32 listed entries and track constructors with nested types.
The runner checks each primary diagnostic's kind and exact location.

The third check showed that the driver could satisfy the earlier theorem after
changing a timer flag on refusal, redating an attempt or discarding a measurement.
All three edits are controls. Four more check the refusal guarantee after separation
and remove clauses from dispatch, the step relation or the theorem. The audit now
checks the T12 tag for both deleted loss-estimation functions.

The fourth check exposed an opening trace that could show an invented keepalive
before a setter overwrote it. The driver, public theorem and its caller now require
the opening settings for every setup. Three controls cover the changed trace and
the two contract omissions. Eight more check the [body equations](src/ports/wg/definitions.rs),
including journal numbering, page identity, log growth and tunnel validity.
The lock checks its three closed views locally. The [caller lemmas](src/ports/wg/published.rs)
still derive the consequences of these definitions.

The fifth check showed that the driver could consume a draw before creating the table
and report the original history on an idle run. The driver now returns the table and
a tracked receipt alongside the tunnels, replies, trace and draw history. The public
contract ties them to one another. The independent caller opens the returned lock,
checks each page and proves equality with the full generator history in `history_fixed`.
This also covers a run with no setups. The extra-draw control fails at both the
initial history and receipt equalities.

## Scope and decisions

- **Shape** — one local node, no interleaving of owed effects, no restart recovery. Calls run
  one at a time, in any order. A restart creates a fresh instance. The table lock and ownership
  tokens support index uniqueness. The proof does not cover concurrent device schedules.
- **`source: code`** — an 8,192-counter window, a 256-packet queue, raw unpadded sends, session
  replacement, timer clock, selection ties, queue retry order, key changes, refusal frame and
  statistics accounting. The 90-second retry budget is also `source: code`. While a handshake is
  in progress, a new explicit transport send attempt keeps the original start time. Section 6.4
  of the paper resets the budget in that case. The proof covers the code's rule.
  Receive counts include decrypted padding. Replacement protects the last three sessions
  and the one in use. Expiry, key changes and resets can clear them.
- **Environment** — the device supplies monotonic time, initial wall time, randomness, allocation,
  fair locking, message decoding, routing, MAC checks and rate limiting. Both clocks are below
  2^61 seconds and wall time is nonnegative Unix time. The proof uses eight uninterpreted
  cryptographic functions. The host fixes output widths and the 16-octet size change for
  sealing and successful opening. The proof gives no secrecy, authenticity or key-erasure
  guarantee. It omits loss estimation, logging, debug output and MTU callback effects.
  Index generation must eventually find an unused number when one exists. The exhaustion call
  cannot return under its host contract.
- **Timers** — durations are nanoseconds. Session age uses the last timer run. No guarantee covers
  retries, timely renewal, keepalives, the lifetime of a cookie or eventual delivery.
  Some timer fields and slot choices are only bounded.
- **Index lifetime (T7)** — the driver keeps all tunnels through return. The port uses explicit
  internal releases because Verus disallows taking the table lock in `Drop`. External destruction
  differs from upstream. Dropping an index or a returned tunnel leaves its reservations in a
  surviving port table. Queries still report them in use and later draws skip them. The paired
  tests check that upstream releases one standalone and two tunnel reservations, the port retains
  all three, and both retain the survivor's two. The proof covers live uniqueness through return
  and gives no guarantee of release or correspondence after external teardown.
- See [assumptions and omissions](docs/ghost-log/wg/spec.md#assumptions-and-omissions) for
  queue order, generator history, clock sampling and fields with limited guarantees.

## Findings and licenses

**F1 is an ordinary bug.** Upstream can send on an unconfirmed responder session and lose
traffic. The port skips the current slot when installing a session. Clause 4 holds for the
corrected port. GotaTun requires human involvement in reports under its
[contribution policy](https://github.com/mullvad/gotatun/blob/main/CONTRIBUTING.md#ai-assisted-contributions).
Nothing was reported upstream. The [findings](docs/ghost-log/wg/findings.md) also cover the public
boringtun counter-limit issue. We used boringtun as evidence from the same lineage. Only GotaTun
has a refinement proof here.

ReFlex uses [MIT](LICENSE). The port retains [MPL-2.0](src/ports/wg/LICENSE)
and [BSD-3-Clause](src/ports/wg/LICENSE-CLOUDFLARE) for the respective upstream contributions.
