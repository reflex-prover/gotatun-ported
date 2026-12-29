# GotaTun: spec changes

Changes to the specification, the theorem or its views after the first proof, each with its reason.

| Change | Reason |
|---|---|
| Clause 3 of the Property is split. 3a is about the timestamps accepted, 3b about those sent, 3c about the encoding | The code does not prove 3b as the row words it; it stays in the [property map](property-map.md), marked `not proved` |
| `From::Raw`: the caller may send a packet that is not padded, and such a packet never waits | `encapsulate_with_session` is public and takes it as it is. The model padded every packet of the caller |
| Review round 1, the time of day: `Host::dates`; `opened_right` says that a tunnel starts from the reading that the wall clock gave while it was opened, one for each tunnel (3c) | The time of day was only below a bound. A tunnel could start at 1970, or take the steady clock for it, and after a restart the peer would refuse every handshake |
| Review round 1, the host: its traits have no function with a body (`gates.py`), and `theorem_stated` is about any host that does what `contracts.rs` says | A new host function with a body of its own could send anything, and no log would have it |
| Review round 1, fields: `fields_fixed`, `kinds_fixed`: a message is what its fields in the view are, and there are no other kinds of messages, results and errors | A message could have a field that its view leaves out, such as a wrong type octet |
| Review round 1, errors: `errors_fixed` says which errors name no reason, both ways, and that no two name the same; `given_fixed` says what such an error gives | An error that names no reason could stand for one, and a caller be told of a replay as an internal fault |
| Review round 1, where an index comes from: `Rng::rolled`, `Index::number`, `Journal::numbered`, `draws_right` (5a) | The property map said that `fed` claims it, and it did not. The indices could be 0, 1, 2 and so on. What is claimed now is in [spec.md](spec.md) |
| Review round 1, `contracts.rs`: the reasons of `decapsulate_with_session` and `parse_handshake_anon`, the exact answers of `has_active_session`, `time_since_last_handshake`, `stats` and the readers of the settings, what both setters set, the tuning that a tunnel begins with, `in_use`, `next_id` and `free` | Seven contracts were said again more weakly than they are, or not at all, so each could be wrong together with its code |
| Review round 1, the settings: `ran` says that no call changes what the caller set | A new key could turn the keepalive off |
| Review round 1, the lock: `lock.rs` and `Turn`; `ready` says that the lock is not held | A call could wait for the lock that its own thread holds, or return without giving it back, and the next call would never return. The specification said that each call gives what its contract says |

Of the 39 wrong ports of round 1, 15 verified before these changes. All 39 are kept in [wrong_ports.py](../../../scripts/wg/wrong_ports.py), adapted to the
source as it is now, with eleven more of our own for what the changes added. Each is rejected.

Review round 2 found nine holes with 35 wrong ports, of which 14 verified (its numbers are x01 to x35):

| Change | Reason |
|---|---|
| Fields (x01, x02, x32): `tunnel_fields_fixed` and `parts_fixed` name every field of the tunnel and of what it is made of, and `surface/api.txt` has the fields, constants, derived traits, implementations and public functions of the port, which `gates.py` compares. [spec.md](spec.md) lists the fields that no claim speaks of | `fields_fixed` was about messages and keys only. A tunnel could keep a message in a field of its own for the caller to send, and no log had it |
| Which number becomes an index (x09): the table's book has a page for each tunnel with the numbers that it took and their places; `draws_right` says also that a number which made no index was one that an action had already, and that a tunnel's places increase | An index could be the least of many numbers drawn. The claim asked only that it was drawn |
| Draw timing remains outside the claim. A skipped draw repeats the value of an earlier allocated position | `Journal::numbered` constrains page contents at call boundaries. It does not place the corresponding draw within that call |
| A refusal (x05): when `handle_incoming_packet` gives an error, every field but the log is as before, in its contract and in `tunnel_takes` | "Nothing changes" was true of the model's state only. A refused message could count as a sign of life |
| Settings (x03, x04, x07): `Settings` has the interval, the tuning and the preshared key; `ran`, and the contracts of the two functions that take a data message by themselves, say that they stay. `chosen` in the theorem: at the end each tunnel has what the caller said last | The contracts of `encapsulate_with_session` and `decapsulate_with_session` did not have the settings, and no preshared key could be told as a key of zeros |
| Every public function is called by its type and name in `contracts.rs` or `published.rs` (x08, x10, and those that were not tried); `surface/inside.txt` is gone. Functions that upstream does not publish are not public here either | A name in that list was taken for a helper whose contract others use, and nothing checked that |
| `padded` gives the exact length (x06), `messages_new` the two lengths of the messages (x11) | Each said less than the code does |
| Implementations of traits are listed in `surface/api.txt` (x12) | The gate looked for `pub fn` only |
| The clock (x33) uses `Host::looks`. The aggregate bound in `fed` is twice the call's action count. Opening uses two reads per setup in aggregate | A call could read the clock until time had passed. These counts do not identify the individual readings |

All 35 are controls in `wrong_ports.py` now, with twelve more of our own for what these changes added. Each is rejected.

Review round 3 found three holes with 32 wrong ports, of which 4 verified (its numbers are y01 to y32):

| Change | Reason |
|---|---|
| Which session makes room (y01): `may_go` says that none of the last three made goes, and that every older one that stays is confirmed. In the code's fields: `turn_ok` ([ring.rs](../../../src/ports/wg/ring.rs), `in_turn`) | The model asked only that it is not the one in use. A ring with two places in use verified, and the property map had "the eight sessions" as a clause |
| Attempts (y31, y32): `attempts_fixed` says that no attempt of the peer is kept between two calls, and what the kept attempts of ours hold | Only `HandshakeState::wf` ruled it out, and nothing said that a second time. A tunnel could keep a chaining key, or a packet with a nonce, in a state that the calls never leave |
| Times (y02): `times_fixed` says that no time of the tunnel is later than its clock, and that each deadline is within the tuning | [spec.md](spec.md) said the first, but only `Timers::wf` had it. The time of a packet could become the time of the next one |
| The other fields, which no wrong port of the round used: `party_fixed` (keys, first readings, timestamp, cookie) and `slots_fixed` (sessions and windows, bit by bit). New in the coupling for them: the bits of counters that are still to come are 0, `cookies.index` is 0 as long as there was no message, `current` is below 8 | The same hole for each: `state_match` tied them to the log, and its definition could be changed along with the code |
| `theorem_exec_wg` says that each tunnel is `ready` at the end | So that the above holds of the tunnels that the driver gives back, and not only of the contract of each call |

The reviewer proposed for y01 that "the oldest of those not in use goes". The code does not do that: a session that was in use before
may stay while a younger one goes. What it does is the line above, and four instead of three would not hold: in some orders of the calls the fourth new session
takes the place. Both stronger claims are controls.

All 32 are controls in `wrong_ports.py` now, with fourteen more of our own for what these changes added. Each is rejected.

Review round 4 found five holes with 33 wrong ports, of which 7 verified (its numbers are z01 to z36; three that repeated earlier ones were not counted). Two of
the seven also passed `gates.py`:

| Change | Reason |
|---|---|
| Fields of which only a part was fixed (z01, and a probe of the reviewer with `rx_bytes`): `session_counter` is at most twice the number of sessions made, and no less than that number while it cannot have begun at 0 again, and each call moves it as its contract says (`searches`, `further`); the counters of octets are the sums over the log (`counted`, `counts_fixed`); each time of the timers is one that the tunnel's clock has shown (`times_of`, `times_fixed`); `last_rtt` is that of the last answer | [property-map.md](property-map.md) said that a tunnel holds no keys but those of the sessions and the attempts, while [spec.md](spec.md) named these fields as free. A tunnel could keep octets of the private key there, also after the caller had replaced that key |
| When an attempt was sent (z02): `tried`: `time_sent` is the last reading of the clock in the call that sends it, and no other call changes it; `timely`: it is never later than now | The property map said that a tunnel holds no time that is still to come, and only the times of the timers were bounded. The retry could be put off by any time |
| The types of the fields (z06): `tunnel_types_fixed` and `part_types_fixed` name the type of each | `tunnel_fields_fixed` compares a field with itself, whatever its type is, so a field that was there before could be made to hold a message as well. Only `gates.py` stopped it. Now such a port does not compile with `published.rs` |
| A copy of the timers' tuning, of a key and of a header is what was copied (z07): `copied` | No contract spoke of `clone`. Only `gates.py` stopped it |
| Every loop ends, a call gives the lock back and waits for no other (z03, z04, z05): **stated as resting on `gates.py`**, in [property-map.md](property-map.md) and [spec.md](spec.md) | Verus has no contract for the first, and `lock.rs` is trusted text for the others. The documents read as if the theorem said it. No change of the proof |

All 33 are controls in `wrong_ports.py` now, with 41 more of our own for what these changes added. Each is rejected: z03 to z06 by `gates.py`, all others by Verus.

Compared with the review edits, z01 hides two definitions from the solver and z23 omits the reviewer's local solver limit.
Both keep the same executable changes. The z23 control must fail the assertion about the current session at the default limit.
The reviewer also listed three duplicates. Existing controls cover z22 (w17), z33 (a packet waits and no handshake begins) and z34 (y09).

This was the last wrong-port round. An independent acceptance check followed.

No guard was weakened, and no observed field was dropped.

## Independent acceptance check after round 4

The public theorem originally bounded the number of rows but did not say how
many tunnels each row contained. In particular, a caller could not apply the
pairwise condition to two returned tunnels. The construction and execution
loops now carry the width through every boundary. The device contract and
`theorem_exec_wg` export it for all rows, including the initial and final ones.
`theorem_stated` checks the width, the final separation predicate and its
application to the first two returned tunnels whenever at least two exist.
Removing the exported width must fail that client. The change adds no input
restriction and leaves the transition rules intact.

## Second independent check

The z02 proof above allowed a retained current attempt to take the final
reading on a call that sent nothing. The second check demonstrated this on a
timer call with just Clock. The port and upstream already preserve the time.
The change strengthens the proof without changing the implementation or model.

`Handshake::tried` now reads the call's events. Installing a fresh time
requires the final Initiate, a matching index absent from both old slots and
rotation of the full current attempt to previous. Otherwise any surviving
current or previous attempt must equal an old record. `send_time_fixed`
proves equality of send times by retained index. `clock_only_fixed` uses
`timers_ran` to exclude giving up in one action when an attempt is active.
The controls try to redate a clock-only result, relax that rule, omit the
new send time or lose the time on rotation. `tunnel_call` checks the same
round-trip formula as the incoming entry.

`boundaries_fixed` pins both directions of `ready`, `always_safe`, `ran` and
`went`. `fed` exports the existing host bound for an initiation's stamp
reading. `offered_fixed` uses it and the initial wall bound to prove the
range needed for the encoded order at every call boundary. Equal clock
readings remain possible. The changes impose no new caller premise.

## Third independent check

An incoming error already preserved the concrete tunnel in the handler. The dispatcher
and driver could still change fields that had the same model view. The check demonstrated
this by changing a timer flag after refusal, changing an attempt's send time after checking
index separation and clearing a completed time measurement there.

The dispatcher now preserves the whole tunnel except its journal on refusal. The separation
helpers preserve the entire tunnel. The token disjointness proof needs a mutable borrow
only in the contradictory equal-index case. No executable path changes.

`Trace::tunnels` records the actual vectors in ghost code. `concrete_run` binds them to
the model and host at each call boundary and ends at the returned vector. `concrete_step`
requires the same refusal frame, retained attempt times, settings, search position and
round-trip rule as dispatch. The published lemmas restate the definitions and derive
the field guarantees for an arbitrary call. The controls retain all three edits, add a
refusal mutation before recording a row and try dropping the frame from dispatch, the
step relation or the theorem. No caller premise or abstract transition changed.

The retry budget is `source: code`. The model already retained the start of an active
attempt across another send or wait. Section 6.4 calls for a fresh budget on a new
explicit transport send attempt. The [specification](spec.md) now states this difference.

## Fourth independent check

An overwriting setter allowed a different initial keepalive in the concrete witness even
though the constructor set the requested value. The opening row now has all three
settings chosen at setup. The existing forward updates then determine them at every call.
This restricts the witness without changing protocol actions, the host contract or runtime
behavior. Three controls alter that row before an overwriting setter or remove the guarantee
from the driver or theorem.

The existing consequence lemmas alone missed parts of several definitions. The separate
[body equations](../../../src/ports/wg/definitions.rs) include the entire journal invariant,
page identity, log growth and tunnel validity. Eight controls change these and the opening
and allocation predicates. The lock module checks its closed views over private fields.

The index table's behavior on external destruction is a port limitation (T7), outside the
fixed set of tunnels in this driver. The paired tests check that external destruction leaves
reservations in the port table that upstream frees. It changes no live uniqueness clause.

## Independent check 5

A changed driver consumed and omitted one draw on a nonempty setup with no calls.
The old `draws_right` accepted a witness that still had the original history and
no positions. Live index separation held, but the witness could disagree with the table.

`device`, `theorem_exec_wg` and the independent caller now identify the returned table,
its input history, page count, journal page identities and keys, and the sequence of
positions on every page. The driver also returns a tracked receipt. The table lock
guards the matching authority. At the final read, `behind` records the entire generator
history in both halves. The [coupling](coupling.md) explains how `history_fixed` and
`read_back` use the returned resources to check the actual generator under the lock.
This covers the sequence past the last allocation and requires no minimum number of
setups, calls or allocations.

The executable extra draw and false report are a control. Verus fails the initial
history and the receipt equality. Further controls check the connections between
these contracts, the lock invariant and the caller. The model transitions, host
premises, timing exclusions and live uniqueness clauses are unchanged.
