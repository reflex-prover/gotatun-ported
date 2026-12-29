# GotaTun: the specification

**Not reviewed by a person.**

The model is `src/protocol/WireGuard/`: one end of one tunnel, against a network and a caller that do anything. Its source is the WireGuard
paper (J. A. Donenfeld, *WireGuard: Next Generation Kernel Network Tunnel*, NDSS 2017, <https://www.wireguard.com/papers/wireguard.pdf>);
section numbers are the paper's.

| File | What it states | Source |
|---|---|---|
| `crypto.rs` | The labels, the key derivation, what each part of a message is sealed under, TAI64N. Eight functions have a name and no definition (`trusted.txt`) | 5.4, 5.4.1; libtai's label of a second, 2^62 + 10 + t |
| `messages.rs` | The four messages, and when each is taken | 5.1, 5.4.2 to 5.4.7 |
| `state.rs` | The state of one end and its actions | 5.4.6, 6.1 to 6.5 |
| `safety.rs` | The guarantees; `theorem_wireguard_safe` | below |

## The actions

| Action | Guard | Source |
|---|---|---|
| `Open` | Nothing was opened before; the public key belongs to the private one | |
| `Initiate` | The index names nothing of ours. The port assigns it a position in the generator history (`draws_right`) | 5.4.2, 6.4 |
| `Respond` | The index is free after any allowed removal of an older pending attempt. The initiation opens, its key is the peer's, and its timestamp is greater than all before it | 5.1, 5.4.3 |
| `Complete` | The response is to an initiation of ours that still waits, and opens. An empty packet confirms it at once | 5.4.3, 6.3 |
| `Cookie` | It is for the last handshake message sent, and opens | 5.4.7 |
| `Deliver` | A session has the index. The counter is below the limit, not too far behind and not seen before. The packet opens | 5.4.6 |
| `Refuse` | One of the four guards above fails. The model state stays the same and the caller learns why. In the port only the tunnel's journal may change | Entry and device contracts, `source: code` |
| `Send` | The session in use is confirmed and below the limit | 5.4.6, 6.1, 6.3 |
| `Wait` | `Send` is not possible | 5.4.6 |
| `Clock` | None. Sessions older than 180 seconds go. After nine minutes without establishment or 90 seconds of trying, clear sessions, pending attempts, the current selection and the waiting queue. Retain accepted timestamp history | 6.2 to 6.4 for durations. The retry budget is `source: code` as explained below |
| `Restart` | There is no session and no attempt | |
| `Reset`, `SetKey`, `SetPsk` | The public key belongs to the private one | |

The steady clock never goes backwards. The time recorded for an action is bounded by the host readings before and after its call.

## What is proved of it

`theorem_wireguard_safe`: in every state of every run (`holds`),

- each fact of the history `fits` those before it:
  - a session is a new one;
  - the counter of a packet sent is greater than all sent before it under that session, and below Reject-After-Messages; local confirmation had occurred; and the session was at most 180 seconds old by the tunnel's clock;
  - the counter of a packet accepted was never accepted before under that session, and is below Reject-After-Messages; the session was at
    most that old;
  - the timestamp of an initiation accepted is greater than all accepted before it;
  - the time stamped on an initiation sent is not earlier than any before it;
- no index names both a session and an attempt of ours; and as both are maps from an index, none names two of either;
- no session is older than 180 seconds by the tunnel's clock.

`shown` records local confirmation. An initiator has accepted the response that made the session.
A responder must have accepted a transport packet under that session. The model makes no
identity or authentication inference. Counters are per session number, even if key material
repeats. Incoming timestamp history belongs to one tunnel, including across a tunnel reset.
Another tunnel for the same peer starts its own history.

## Choices

- **The tunnel's clock** uses the timer baseline and last timer update (`source: code`).
  Reset and restart also update the baseline. Packet processing can occur between updates. Sections 6.1 and 6.2 have no clock of
  this kind. A host that does not run the timers keeps old sessions in use ([host contract](host-contract.md)).
- **The 90-second retry budget** is `source: code`. Section 6.4 resets the budget on a new explicit
  transport send attempt. In the [pinned implementation](https://github.com/mullvad/gotatun/blob/5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee/gotatun-noise/src/lib.rs#L433-L450)
  the timer starts when an initiation begins with no handshake in progress. In `advance`,
  `Initiate` sets `began` only when `trying` was empty. A retry, `Wait` or `Send` while trying
  keeps that start time. A new packet can therefore be followed by expiry less than 90 seconds later.
  The proof does not establish the paper's reset rule.
- **The window** is 8192 counters. `source: code`: the paper leaves the size open. A counter exactly 8192 behind the next one is still taken.
- **256 packets wait** for a session; more are dropped in silence. `source: code`.
- **An unpadded packet** may be sent (`From::Raw`), for the caller's cover traffic. `source: code`: the paper pads all.
- **Session selection** follows 6.3 with a code-specific tie rule (`source: code`). Birth is the
  timer clock at establishment. Completion selects the initiator session. When receiving data,
  a session whose birth reading equals or exceeds the current one wins, even if it was created
  earlier in the same tick.
- **A new session may push out an old one** (`may_go`), but not the one in use, and none of the last three made: section 6.3 speaks of a previous, a
  current and a next session. When one goes, every older one that stays has its local `confirmed` flag set. `source: code`, but for the number three.
- **A new preshared key** leaves the sessions as they are; a new private key drops them. `source: code`.

## Assumptions and omissions

- **Cryptography.** The model has eight uninterpreted functions with no cryptographic axioms.
  The executable host contract fixes output widths, a 16-octet expansion on sealing and the
  corresponding reduction on successful opening. It makes no guarantee that sealing followed
  by opening succeeds. The proof establishes no secrecy, authenticity or forward secrecy.
- **Clock inputs.** Wall time is nonnegative Unix time. Both clocks are below 2^61 seconds.
  The steady clock is nondecreasing. Setup binds one wall sample per tunnel in order and
  two steady reads per setup in aggregate. The model bounds steady readings by the call interval.
- **Scope.** One local device runs sequential calls on existing tunnels, with one shared table.
  Only `Op::Outgoing` has the caller's 65,535-octet bound. `Raw` and incoming messages have no such premise.
  The host supplies the MTU value. Callback side effects and concurrent device schedules are outside the proof.
- **Messages are their fields.** The codec of the octets, and the check of the reserved octets, are the host's.
- **`mac1` and `mac2` of what arrives** are the host's to check, as is the decision to answer with a cookie. What this end puts into its own
  messages is claimed.
- **When the timers act** is claimed only for the ends in the table: 180 seconds, nine minutes and 90 seconds. **Nothing says that a handshake is
  tried again, or that a session is renewed after 120 or 165 seconds, or that a keepalive is due after 10**, or that any of these does *not*
  happen earlier: a run of the timers may give nothing, an initiation or an empty packet (`timers_ran`).
- **"Once every Rekey-Timeout"** (6.1) is not claimed.
- **Rekey-After-Messages** (6.2) is not in the model, and not in the code.
- **The 120 seconds of a cookie** are in the model (`run_timers`), but no property is stated about them.
- **A timestamp may be sent twice.** Two equal readings can give two initiations the same stamp.
  A receiving instance following this guard that accepted the first will refuse the second.
  The theorem makes no prediction about a remote peer. Generated timestamps never decrease.
  The encoding claim covers generated timestamps, with no canonical-time check for received bytes.
- **How many sessions stay**, beyond the last three made and the one in use, is not claimed. The code has eight places, but it does not always
  give up the oldest, so three is the most that holds of it. A ring of seven would do as well.
- **Index release** is outside the guarantee. The driver keeps its fixed set of tunnels through
  return. Unlike upstream, dropping a standalone index or returned tunnel leaves its values in a
  surviving port table. Queries still report them in use and later allocations skip those values.
  Correspondence ends before external teardown (T7). Internal release calls are explicit.
- **Generator history.** The returned table starts with the input generator's history.
  The reported history equals the entire sequence observed under its lock at return,
  including any draws after the last allocation. Each setup has one journal page in
  that table. The reported positions are the positions stored on those pages.
  Each allocation uses a distinct draw position in the run. Positions
  increase within each tunnel. A skipped draw repeats the value of an earlier allocated position.
  There is no per-call prefix or global allocation order across tunnels. The proof does not put
  a draw in the call that uses it, require that a skipped value was still live or prevent later
  reuse. Randomness is a host responsibility.
- **`in_use`** is claimed one way: it says yes of an index that somebody has. It may say yes of one that nobody has.
- **The statistics.** The counters are the sums over the log (`counts_fixed`): one of the octets of all messages that went out, the other of those of the handshake
  messages that were taken and of the packets that the caller got. `source: code`: a cookie that comes in is not counted, and a data message counts without its
  header and tag on delivery, including any padding in the plaintext. The transmitted count includes the header, any padding and the tag. Both begin at 0 again after the greatest number. The last round trip is set by the call
  that takes an answer (`tunnel_takes`): the time since the attempt was sent, by the host's clock, in milliseconds, of which 32 bits are kept. `stats` gives these
  three as they are (`tunnel_statistics`).
- **Omitted diagnostics.** The port omits floating-point loss estimation, its packet-count helper,
  debug formatting and logging. The claim covers neither the loss estimate nor diagnostic output.
- **The settings** at row zero are the supplied keepalive interval and preshared key and the
  default timer parameters (`chosen` on the empty sequence). Each subsequent row applies
  `tuned` to the targeted tunnel and leaves the others unchanged, even if the first call
  overwrites a setting. When a keepalive is due under them is not claimed (above).
- **Fields with limited guarantees.** The following details have no exact update rule for successful calls.
  The refusal guarantee still covers all of them.
  - for the timers, what decides when they act: two bits, `is_initiator` and `persistent_keepalive_due`, and `jitter_rng`, the caller's own generator, which
    draws the deadlines;
  - also for the timers: `want_keepalive`, `want_handshake`, the times of the last packets (`TimeLastPacketReceived`, `TimeLastPacketSent`,
    `TimeLastDataPacketReceived`, `TimeLastDataPacketSent`, `TimePersistentKeepalive`) and the session time of an empty slot. Each is 0 or a time that the tunnel's
    clock has shown, and which one is not claimed. The four deadlines lie within the tuning;
  - for the ring: `current`, below 8, when that slot is empty; and in which slot a session is;
  - whether `previous` is `None` or `Expired` when it holds no attempt.

  It has no others (`tunnel_fields_fixed`, `parts_fixed`), and each is of the type that is said there (`tunnel_types_fixed`, `part_types_fixed`). What each of the
  rest holds between two calls follows from `party_fixed`, `attempts_fixed`, `slots_fixed`, `times_fixed` and `counts_fixed`.
  The model gives bounds for some fields. The device theorem also gives their concrete changes at every call.
  - `session_counter`, the slot at which the search for a place begins, is at most twice the number of sessions made, and at least that number while twice
    that number fits in a `usize` (`slots_fixed`). A call that makes a session moves it by one, or by two if it came past the slot in use (`tunnel_takes`);
  - `attempts_fixed` bounds `time_sent` between setup and now and bounds the measured duration
    `last_rtt` by the tunnel age. In the call contracts, `send_time_fixed` requires a fresh index in
    the final Initiate to install a new attempt. Its send time is the last steady reading in the call,
    which may follow the stamp reading. A retained attempt keeps its time across both slots.
    `clock_only_fixed` rules out redating on a timer call with just Clock. `tunnel_call` and
    `tunnel_takes` compute the round trip from the matching slot before consuming the attempt.
    The ghost trace retains the concrete tunnels alongside the model states. `concrete_run` relates each
    adjacent pair by `concrete_step` and equates the last vector with the returned tunnels.
    `device_call_fixed` gives the time guarantees at any step. The measurement starts at None.
    A refused decoded message preserves every field except the journal, including all the fields
    listed above. A call preserves every other tunnel in full. This is a call-boundary guarantee.
- **Returning calls.** If all indices are occupied, `Rng::exhausted` never returns. Otherwise
  progress relies on successful allocation, host operations returning, the generator's progress
  measure and fair locking. Lock use and release depend on the checked text of `lock.rs` and
  `gates.py`, including exclusion of unchecked loops. These are additional to the theorem.
  The steady-read count in `fed` is bounded per call by twice its action count. This does
  not identify exact samples or bound the reads in any one action of a multi-action call.
  No bound on computation time, successful handshakes or eventual delivery is proved.
- **Queue retries** move a still-blocked packet to the back after removing it from the front (`source: code`). A poll can return None while packets still wait.
- **Nothing is kept across a restart.** A new instance has seen no timestamp, so it may take an initiation that an earlier instance took.
  Section 5.1 accepts that.
- **Memory:** allocation is assumed to succeed.
- **Secrets are not wiped.** Upstream overwrites a preshared key when it is dropped; the port's is a plain array, and nothing is claimed of either.

OwlC and earlier models verify the handshake and the transport under a cryptographic model. Here the subject is the state around it: the
window, the rotation of sessions, the timers and the indices. The counters of nonces are in both.
