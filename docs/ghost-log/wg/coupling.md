# GotaTun: coupling

Each tunnel holds a ghost journal ([journal.rs](../../../src/ports/wg/journal.rs)): the log, what was received and what was sent. `Journal::act`
records one action as one closed segment: its trigger, which holds everything that the action takes from outside; one `Set` of the state; its
messages and the close. The correspondence holds at operation boundaries. For example,
`update_timers` records Clock before updating TimeCurrent and applying expiration.
`Journal::act_with` is `act` for the two actions that give an index: it also takes the number of the generator that the index is.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Tunn::state_match` in [tunn.rs](../../../src/ports/wg/tunn.rs): the log's state is `Tunn::state`, field by field, and `ring_ok` ties the eight slots to the sessions |
| IOMatch | `Journal::io_ok`: the I/O records are projections of journal actions. Operation arguments and results are tied by `call_right` and the entry contracts. Calls can add zero actions |
| LogLegal | `Journal::inv`; `act` needs the guard `can` in the state before it |
| Growth | `log_grows`, in `did` |
| Composition | `theorem_exec_wg`: `theorem_log_refines` on each log, then `theorem_wireguard_safe` on every state of its trace |
| Concrete calls | `concrete_run` ties the complete vector after opening and each subsequent vector to the state and host rows. The final vector equals the returned tunnels |

## The code against the state

| Code | Relation | Says |
|---|---|---|
| `Tunn::sessions` and `session_timers` | `held`, `is_one` ([ring.rs](../../../src/ports/wg/ring.rs)) | Each slot holds one of the model's sessions, with its keys, its counters and its age; none is in two slots |
| `session_counter` | `in_turn` ([ring.rs](../../../src/ports/wg/ring.rs)) | How long ago the session in each slot was made at least, by how far the search has come since; and of two sessions the search comes to the older one first, unless the other is confirmed. So the one that goes may go (`may_go`) |
| `session_counter` as a number | `searches` ([ring.rs](../../../src/ports/wg/ring.rs)) | The search went one or two slots on for each session made |
| `ReceivingKeyCounterValidator` | `is` ([session.rs](../../../src/ports/wg/session.rs)) | A bit of the window is set exactly if that counter was accepted; those of counters still to come are clear |
| `Handshake::state` and `previous` | `pending`, `trying` ([handshake.rs](../../../src/ports/wg/handshake.rs)) | The initiations that a response may still answer |
| `time_sent`, `last_rtt` | `timely`, `tried` ([handshake.rs](../../../src/ports/wg/handshake.rs)), `send_time_fixed`, `clock_only_fixed`, `tunnel_call`, `device_call_fixed` | A fresh Initiate installs the final clock reading. A retained index keeps its original time through rotation. Complete measures from the matching slot. All other calls preserve the measurement. |
| `tx_bytes`, `rx_bytes` | `counted` ([notes.rs](../../../src/ports/wg/notes.rs)) | The octets of the messages in the log, but for the turns of the counter |
| `Timers::timers`, `session_timers`, `want_keepalive`, `want_handshake` | `times_of` ([notes.rs](../../../src/ports/wg/notes.rs)) | Each is a time that the tunnel's clock has shown (`shown_times`), beside what `held` and `state` say of some of them |
| `Index` | An ownership token, one for each index | The table's lock guards the tokens, so an index in hand is nobody else's. The public row width and `run_right` together establish 5b |
| `Table::book`, `Journal::page` | A ghost map with one page for each tunnel: the numbers that it took, each with its place in what the generator gave. The lock guards the book, the tunnel holds its page | `new_index` writes the number on the page, and `book_right` holds of the book after it: each number that the generator gave is on a page, or was on one when it was passed over. Between two calls the numbers on a page are the indices in the log, in order (`Journal::numbered`); within a call at most one is owed (`Journal::owes`). At the end the driver reads the pages against the book (`behind`) |
| `Table::observed`, `Receipt` | Two halves of a vstd ghost variable identified by `Tokens::observation` | `behind` updates both halves to the locked generator history. `history_fixed` uses agreement to identify the exact sequence at return. |
| `Tunn::turn` | A token: whether this thread holds the table's lock | `lock` needs it free, and every call gives it back free (`Tunn::wf`) |
| `packet_queue` | `octets` | The waiting packets |
| `persistent_keepalive`, `params`, `preshared_key` | `Settings` | What the caller chose. Only the last is in the model's state too |

Three fields of the state are the log's, not the code's: `past` (the history that the guarantees speak of), `made` (the number of
sessions so far) and `seen` (the last reading of the clock). `sessions` is the log's too, but `ring_ok` ties each part of it to the code.

[published.rs](../../../src/ports/wg/published.rs) derives field properties in `party_fixed`,
`attempts_fixed`, `slots_fixed`, `times_fixed` and `counts_fixed`.
The equations in [definitions.rs](../../../src/ports/wg/definitions.rs) also check the full
predicates without any readiness premise. Follow `readiness` through `coupling` and
`journal_invariant` to `journal_state` for numbering and both I/O histories. For an individual
call, `log_growth` includes page identity, events, the exact suffix and log extension.

In the driver, `call` carries the handler's refusal guarantee and `part_all` preserves the entire
tunnel. `turn` records the vector after the call in the ghost trace. `make_all` joins adjacent
vectors without a gap. Only the target tunnel can change and on an incoming error only its
journal can change. The concrete rows contain ghost observations of values, with no runtime
copy of the tunnels or their keys.

The lock permits a generator to advance after an observation only if a page records
an allocation at or beyond the observed length. During a search, collisions can advance
the generator while the lock is held. A successful insertion records its position before
unlocking. The caller in `theorem_stated` locks the returned table again in `read_back`
and checks each journal page against the book. Every recorded position precedes the
length of the reported history by `draws_right`. This rules out a later allocation,
so the locked generator's full history equals the receipt, even for an empty book.
Future calls may allocate again. The equality concerns the returned pages and receipt.

## Outside the model state

- Raw Unsent and empty queue polls can have zero actions. The settings (`set_persistent_keepalive`, `dangerously_set_timer_params`) and the readers: the model has no state for them. `answers` says
  that the setters take no action. The opening row equals `chosen` on the empty sequence.
  `concrete_step` applies `tuned` only to the target. The last row equals `chosen` on the
  full sequence. The direct setter and reader contracts are in `contracts.rs`.
- The timer details listed under “Fields with limited guarantees” in [spec.md](spec.md).
