# Recovery paths at 5cd41ce4

[scenarios.rs](../../../scripts/wg/scenarios.rs) supplies the same schedules and assertions to
[recovery.sh](../../../scripts/wg/recovery.sh) on unmodified upstream and
[diff.sh](../../../scripts/wg/diff.sh) on upstream and the compiled port. Each implementation consumes
its own peer's messages at corresponding positions because ephemeral keys differ. The paired run
compares the source of each reply, result or error, delivered bytes, visible packet fields and
queries. It lists the tunnel entries and host-only steps for each group. Additional direct checks
cover the parser, decapsulation, table, timers and PSK. The [verification summary](verification-summary.md)
gives exclusions. Tests sample the groups. The inventory below also covers branches that are
unreachable under the contract, host obligations and outcomes without a timing guarantee.

| Group | Paired exercise |
|---|---|
| R1 | Retry after the default jitter interval, delayed previous response, refusal of its duplicate |
| R2 | Give up after 90 seconds, repeated expiry, empty queue and a new start |
| R3 | Offer 300 before completion, drain exactly 256 in order and poll the empty queue |
| R4 | Expire a session older than 180 seconds, refuse late data and try a new initiation |
| R5 | Report expiry after 540 seconds without establishment |
| R6 | Reordering, repeated counters, a large jump and both sides of the 8,192 boundary |
| R7 | Host MAC rejection, tunnel opening errors, then valid messages |
| R8 | Equal and earlier incoming initiation timestamps |
| R9 | Missing or superseded attempt, another peer and a mismatched preshared key |
| R10 | Missing cookie context, wrong or stale index, opening failure, valid cookie, use and expiry |
| R11 | Default keepalive, no-reply retry and initiator renewal after sending or receiving |
| R12 | Reset, private key and PSK replacement, table membership before and after |
| R13 | Simultaneous initiation, completion, first empty packets and subsequent transport in both directions |

## F1 on upstream alone

After the 13 shared groups, [recovery.rs](../../../scripts/wg/recovery.rs) checks
[F1](findings.md) on two fresh pairs of tunnels in one process. It checks the response index
and the receiver index and counter of every responder data packet. With the first response
undelivered, the fresh responder emits data at counter zero. The second pair completes a
handshake and confirms it with an empty transport packet. After an initial send at zero,
the next seven sends use the confirmed session with counters 1 through 7. The eighth and
ninth use the eighth new initiation's index with counters 0 and 1. No response to these
nine initiations reaches the initiator. A change in these results fails the upstream test.
The corrected port skips the current slot, so F1 is outside the paired equality checks.

## Arm inventory

Line numbers refer to the pinned [gotatun-noise/src](https://github.com/mullvad/gotatun/tree/5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee/gotatun-noise/src).
For a decoded incoming call, `objection`, `took` and `why` specify the reason and reply.
`handle_incoming_packet` also preserves the executable tunnel fields on refusal. Direct
`decapsulate_with_session` returns an error without appending a refusal. Host admission
errors occur before either tunnel call.

| Sites | Arm and disposition |
|---|---|
| lib.rs:164–205, handshake.rs:506–551 | R12. Reset clears sessions, pending attempts and the queue and restarts timers. SetKey discards attempts and sessions. SetPsk preserves established sessions. See `advance`. Eventual return of all indices is outside 5. |
| lib.rs:220–247, 253–268, session.rs:236–239 | R2–4 and random raw calls. Missing session or spent counter returns the raw packet unchanged (`Unsent`). Normal sends instead try to queue and request a handshake (`sent_or_waits`, 2b). Empty sends skip the nonempty-data tick. The send-limit branch is proved. Only upstream unit tests can set its send counter. |
| lib.rs:273–280, 290, 316, 342, 382 | R6–10, R13. All four incoming variants propagate the selected error as `TunnResult::Err`. A successful cookie yields Done, an initiation a response, a response an empty transport packet and data the full plaintext. |
| lib.rs:150–151, 253–257, 294–295, 365–376 | F1. Storing the unconfirmed responder session in the current slot makes it immediately eligible for sending. The port preserves the current slot until selection, as required by clause 4. |
| lib.rs:319–324, 349–376, 384–387 | R1, R11, R13. The fresh session's first send at zero cannot hit the limit (2). Selection keeps the current slot if equal, switches from an empty slot or on a birth-time tie or later birth. See `newest`, `may_go`, 4 and 5. Empty received data skips the nonempty-data tick. |
| lib.rs:396–422, session.rs:290–297 | R4, R7, R12 and direct calls. No matching slot gives NoCurrentSession. Lookup excludes an inner WrongIndex. At or above the message limit, ConnectionExpired precedes opening (1b). Direct probes use the limit, the maximum and the preceding in-range value. |
| lib.rs:433–458 | R1–2. A pending attempt suppresses an unforced request. Expiry restarts the timer baseline. A fresh attempt ticks the start time. Forced retry retains that baseline and samples another timeout. See `asks`, `initiates`, 3b–c and 5. Retry scheduling is outside the claim. |
| lib.rs:463–483 | R2–3 and random polls. Empty poll returns None. Otherwise remove the front and retry, appending to the tail if still blocked. A new offer to a full queue is lost. See `rest`, `Wait`, `answers`. No eventual drain guarantee. |
| lib.rs:486–526, 539–556 | Empty slots, zero expected packets and zero weight affect only the omitted loss estimate. Padding returns aligned packets unchanged, otherwise rounds up and clamps without shrinking. Oversize relative to MTU can log a warning. The caller supplies the MTU. See `pad`. |
| handshake.rs:78–110, 132–142, 152–181, 203–209, 798, 882 | Host supplies valid crypto operations, exact success lengths, a wall time since epoch and fresh-source calls that return. Opening failures map to InvalidAeadTag. Platform clock, random-source and library panics are outside the model. The rate limiter owns its own MAC helpers. |
| handshake.rs:231–248, 371–413, 589–619 | R7–9 and direct parser. Anonymous static opening fails with InvalidAeadTag or returns both fields. The tunnel separately checks static opening, WrongKey, timestamp opening and strict increase (WrongTai64nTimestamp, 3a). The 12-byte field and opening length rule exclude short timestamp and failed integer conversion. No canonical received-time guarantee. |
| handshake.rs:446, 466, 497–505 | R1, R9, R12. Local key pair must correspond. Absent PSK uses zeros. Only a current InitSent supplies an attempt timer. See `id`, `trying` and the host contract. |
| handshake.rs:639–648, 690, 708–725, 877 | R1, R7, R9, R13. Try current then previous index. Neither gives UnexpectedPacket. Opening failure retains both attempts. Only success consumes the match and sets RTT. The matched variant and InitReceived before response construction exclude the internal panic arms. See `judge_response`, `Complete`, 4 and 5. |
| handshake.rs:741–743, 748–749, 752–766, 776–783 | R10. Missing last MAC gives UnexpectedPacket, mismatched index WrongIndex and failed opening InvalidAeadTag. Host key length permits construction. A successful open of 32 bytes must yield 16, excluding the InvalidPacket conversion branch under the host contract. `judge_cookie` retains the malformed case. Only success stores the cookie. Without a cookie MAC2 is zero. |
| session.rs:117–131, 136–179, 215–217, 302–325 | R6–7. Quick check permits a new counter or a clear in-window bit. Too old gives InvalidCounter and a set bit DuplicateCounter. Failed opening leaves the window alone. Only success marks and increments the statistic. The second age and repeat errors (both InvalidCounter) are excluded by exclusive access after the quick check. Mark next, fill a gap, clear intervening bits or clear all on a full-window jump. See `judge_under`, 1. |
| session.rs:197–199, 242–279 | Host key construction, allocation, buffer layout, encryption success and wire conversion. Typed data construction removes failed buffer and kind conversions. See 2 and the codec contract. |
| timers.rs:141, 179–196, 227–245, 259–265 | R1, R11–12 and random settings. Zero disables persistent keepalive. Timer clear resets the baseline fields. Failed duration subtraction falls back to zero. Pending requests suppress duplicate scheduling. Fixed or reversed ranges use the start, otherwise the host samples inclusively. Exact scheduling is outside the claim. |
| timers.rs:281–305, 312–343 | R2, R4, R10. Drop occupied slots strictly older than 180 seconds, skipping empty ones. Already expired gives ConnectionExpired again. Otherwise an old cookie is cleared at timer update. See `drop_old`, `run_timers`. Rate-limiter reset belongs to the host. |
| timers.rs:346–374 | R1–2, R5. At 540 seconds without establishment or 90 seconds of trying, `hopeless` clears attempts, sessions, current selection and waiting packets. Accepted timestamps survive. Return ConnectionExpired. A pending attempt may retry at its sampled timeout. See `timers_ran`. |
| timers.rs:375–414, 416–453 | R11 and random settings. Without a pending attempt, initiator send and receive age or unanswered data can request a handshake. A handshake takes priority over delayed and persistent keepalives. An empty send can itself wait or initiate. Otherwise return None. `timers_ran` constrains results, leaving the exact triggers and deadlines open. |
| timers.rs:459–489, 506–519 | R4, R12 and random settings. Empty current slot gives no elapsed time. Subtraction saturates. Zero keepalive reads as absent. Disabling clears its timer and enabling sets the due flag. See the reader and setter contracts. |
| index_table.rs:45–62, 75, 82–90 | R12 and the shared-table check. Retry on collision, retain an index on success, release explicitly on internal paths. Lock poisoning and random-source failure are host exclusions. Progress requires a free value and the host draw measure. Exhaustion is nonreturning. Clause 5 concerns live ownership. |
| index_table.rs:82–90, 107–111 | T7. External teardown lies outside the fixed-owner trace. The paired shared-table check drops a standalone index and one of two returned tunnels. The surviving port tables retain all three abandoned reservations that upstream frees. Both tables still report the other tunnel's two indices live. |
| rate_limiter.rs:191–235, errors.rs:14 onward | R7, R9–10. Host decode, MAC and cookie replies are separate from tunnel errors. Error declarations alone do not imply a reachable arm. Errors without a modeled reason are excluded by the typed boundary or belong to the host. |

The component has no durable writes, partial I/O, persisted prefix or storage resume.
A device restart creates a new instance. The model's Restart action resets timer baselines.
