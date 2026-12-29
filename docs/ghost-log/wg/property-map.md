# GotaTun: property map

**Shape.** Several nodes: no (each clause is about one end; the messages that arrive are arbitrary). Interleaving: no (a tunnel is called
with `&mut self` and finishes its effects before it returns; the one thing that tunnels share, the table of indices, has a lock of its own).
Restart: no (nothing is stored; a restart builds a new instance).

`theorem_exec_wg` in [exec_bridge.rs](../../../src/ports/wg/exec_bridge.rs) runs any number of tunnels sharing one table.
The driver accepts any sequence of the 11 `Op` variants on existing tunnels, subject to the outgoing packet bound.
Direct utilities have separate entry contracts. For every tunnel, `always_safe` gives `holds` in every state of its log. `logged` ties the log to
the modeled I/O of each action. `run_right` ties every call's input and result to the actions that the call took.

**Units of comparison.** Clauses 1 and 2 compare accepted or transmitted counters within
a single session number, including the initial empty send. A stored next counter can reach
the limit. Distinct sessions need not have distinct key bytes in this model. For clause 3,
one tunnel instance represents one peer relationship. Two setups with the same peer key do
not share a timestamp history. Clause 3c covers generated fields. Received timestamps are
compared as opened 12-byte values without a canonical-time check. Confirmation in clause 4
is a local fact about accepted messages. Clause 5 covers live indices at call boundaries.

| # | Clause (the row's Property) | Source | Model ([safety.rs](../../../src/protocol/WireGuard/safety.rs)) | Conjunct for the port |
|---:|---|---|---|---|
| 1a | A receive counter is accepted at most once (sliding window) | 5.4.6 | `fits`, `Took`: `c != counter` for all before it; `judge_under` | `always_safe`; `took`: data is given to the caller exactly if `objection` is none; `counters_once` |
| 1b | and never at or above Reject-After-Messages | 6.1, 6.2 | `fits`, `Took`: `counter < message_limit()` | the same |
| 2a | The send counter strictly increases | 5.4.6 | `fits`, `Sent`: `c < counter` for all before it | `always_safe`; `sends`: what the caller gets is the message with that counter; `counters_increase` |
| 2b | and stays below Reject-After-Messages | 6.1 | `fits`, `Sent`: `counter < message_limit()`; `can_send` | `sent_or_waits` queues a normal packet if there is space and silently drops it if full. `answers` returns a raw packet as Unsent |
| 3a | TAI64N timestamps strictly increase per peer: those accepted | 5.1 | `fits`, `Accepted`: `t < stamp` for all before it | `always_safe`; `took`: an initiation is answered exactly if `judge_initiation` takes it; `stamps_increase` |
| 3b | The same for those sent | 5.1, 5.4.2 | `fits`, `Offered`: `a <= at` only | **not proved:** the code stamps what the clock says and does not compare it with the last one. If the clock gives one reading twice, the stamps are equal. Proved: they never go back (`offers_increase`) |
| 3c | They are encoded as libtai's 2^62 + 10 + t | 5.4.2; TAI64N | `tai64n` in `initiation`; `later_is_greater`: a later time has a greater stamp | `initiates`: what goes out is `initiation(..)` with that field; the contract of `TimeStamper::stamp`; `opened_right`: the time of day that a tunnel starts from is what the wall clock said while it was opened, one reading for each tunnel |
| 4 | The responder sends transport data only after key confirmation | 6.3 | `fits`, `Sent`: `shown(before, nth)` | `always_safe` |
| 5a | Receiver indices are unique within a tunnel | 5.4.2, 5.4.3 | `indices_unique`, `unused` in the guards, `indices_fixed` | `always_safe` for live indices. In `draws_right` each allocation uses a distinct position in the generator history. A skipped draw repeats a value allocated earlier. A fresh draw can repeat a value after release. |
| 5b | and among the tunnels of a device | the same | `all_apart` over the device row | `theorem_exec_wg` gives `states[k].len() == setups.len()` for every k from zero through the operation count. `run_right` gives `all_apart` on every such row. `theorem_stated` pins the width and checks separation on the first two returned tunnels when both exist |

Beyond the row's Property:

- **Index generator accounting (5a and 5b).** In the result of `theorem_exec_wg`,
  `r.4.id().before` is the input history and `r.4.id().pages` is the number of setups.
  Tunnel j has the same table ID and page j in its book. `r.3@.places[j]` equals
  the first components on that page. `Journal::numbered` ties the second components to the log.
  The tracked receipt `r.5` belongs to that table's observation and contains the complete
  reported history. [history_fixed and read_back](../../../src/ports/wg/published.rs)
  prove equality with the locked generator, including any tail, even with no allocations.
  `draws_fixed` and `passed_fixed` give the position and skipped-draw guarantees for this
  sequence. There is no per-call timing or cross-tunnel ordering guarantee for draws.
- `fits`, `Sent` and `Took`: the session is at most 180 seconds old by the tunnel's clock (6.1, 6.2), and `young` says it of every session there.
  The clock is the host's last run of the timers, so this is a contract with the host.
- `logged` covers the inputs and outputs of journal actions in order. `Journal::pass` derives both records
  from the action. The binding to actual operations and replies comes from `call_right`, `answers`
  and the entry contracts. Refused decoded messages count. Raw Unsent, empty polls and keepalive or
  timer settings can have no action. Host decoding and admission failures have no tunnel call.
  `outputs` specifies outgoing messages, including the MACs and the transport index and nonce.
- `call_right`: a call leaves the other tunnels alone, and does what `answers` says for its kind. A message is refused exactly if the
  model objects to it, and the caller learns why (`why`).
- `fed`: every ephemeral key in an action is one that the host gave during that call, in order, and none was drawn for nothing. Every reading of the
  steady clock in an action lies between the host's last readings before the call and at its end; the number of steady reads during the call is at most
  twice the total number of actions. This gives neither a per-action read budget nor an exact
  correspondence to individual samples. The wall history is unchanged.
- For 3b and 3c, `offered_fixed` proves `stampable` on every Offered fact in every returned device row.
  It uses the wall bound from `opened_right` and the stamp reading bound from `fed`. Together with
  `good` for the returned tunnel history this discharges the range premise of `offers_increase`.
- A call returns with the lock of the index table free, and never waits for a lock that its own thread holds: `Turn` in
  [lock.rs](../../../src/ports/wg/lock.rs), for returning calls. This rests on the text of `lock.rs`, which `gates.py` compares, and not on the theorem alone: a
  lock that sets `Turn` and does not let go would verify.
- For every setup, `theorem_exec_wg` and `theorem_stated` bind the opening tunnel's
  settings to `chosen(setups@[j], seq![], j)`. Each `concrete_step` updates the target's
  settings by `tuned` and preserves all other tunnels. Final settings equal `chosen` on
  the full sequence. This covers persistent keepalive, timer parameters and preshared key.
- Live uniqueness through return does not establish table equivalence after external
  destruction. Dropping an owner leaves stale port reservations (T7 in the [ledger](port-audit.md)).
- On a refused decoded message, only the journal can change. The handler and dispatcher
  give this equality in `tunnel_takes` and `tunnel_call`. At every device call, `concrete_run`
  gives `concrete_step` on the actual adjacent rows of `Trace::tunnels`. For a handled error,
  `device_call_fixed` gives `b == Tunn { journal: b.journal, ..a }` for the target tunnel.
  Other tunnels are unchanged. The last concrete row equals the returned vector.
- Each tunnel is as its log says, also in its own fields (`ready` at every boundary via `snapshot` and in individual call contracts):
  `party_fixed`, `attempts_fixed`, `slots_fixed`, `times_fixed` and `counts_fixed` say what that comes to for each field, and [spec.md](spec.md) names those that
  are free. Key fields correspond to the tunnel, peer, preshared key, sessions and attempts. These field relations give no general secrecy
  or memory erasure guarantee. Recorded timer readings are zero or times the clock has shown. Each attempt records the reading at which it was sent.
- `send_time_fixed` relates the two concrete slots before and after each call satisfying `went`.
  A new attempt requires an Initiate with the same fresh index and takes the final host reading.
  A retained index keeps its send time even on rotation. `clock_only_fixed` preserves the entire current
  attempt when the timer call records only Clock. `tunnel_takes` and `tunnel_call` measure a successful
  response from the matched send time in whole milliseconds modulo 2^32. Other calls preserve the last
  measurement. `tunnel_statistics` returns it and the octet sums. `device_call_fixed` proves the
  same timing guarantees over the concrete rows. The initial measurement is None.
- A copy of the timers' tuning is the tuning (`copied` in [contracts.rs](../../../src/ports/wg/contracts.rs)).
- `may_go` protects the last three sessions made and the current session from replacement. Expiry, reset or a key change can still clear sessions.

[contracts.rs](../../../src/ports/wg/contracts.rs) checks public call contracts and host adapters.
[published.rs](../../../src/ports/wg/published.rs) checks field names and types, derives caller
guarantees and restates the theorem. [definitions.rs](../../../src/ports/wg/definitions.rs)
checks both directions of the port definitions on arbitrary arguments. The closed lock
views have their equations in [lock.rs](../../../src/ports/wg/lock.rs). The [text checks](gate.md)
cover the lock implementation, trait declarations, termination attributes and public surface.

The `source: code` clauses cover the refusal frame, timer clock and tie rule, window size, queue capacity and retry order, raw unpadded packets, which session makes room for a new one,
what a new key drops and statistics accounting ([spec.md](spec.md), “Choices” and “Assumptions and omissions”).
The 90-second retry budget is also `source: code`. While trying, a new send or wait retains
`began` in `advance`. The reset on a new explicit send attempt in §6.4 is outside this guarantee.

**Clause 3b is not proved.** The other clauses hold within the units and boundaries above.
