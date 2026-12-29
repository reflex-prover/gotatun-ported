# GotaTun: port ledger

Source: [gotatun-noise](https://github.com/mullvad/gotatun/tree/5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee/gotatun-noise/src) at
5cd41ce4 (release 0.11.0), under MPL-2.0, with older parts under BSD-3-Clause (both licenses are copied into the port).
`lib.rs` is `tunn.rs` here. The ledger distinguishes internal releases from external teardown (T7).

**Lifetime boundary.** Compare the fixed set of tunnels through the driver's return, and standalone
index queries while their owners are alive. Upstream removes the reservation when an owner is
destroyed (`index_table.rs:82–90,107–111`). The port has no destructor or public release method.
Dropping a standalone index or a returned tunnel while keeping its table leaves stale entries.
`in_use` still returns true and a future draw of that value will be skipped. This is a behavior
change outside the supported lifetime. The paired test checks both differences and the surviving
tunnel's two live reservations. They do not count as evidence of teardown equivalence.

The [line ledger](#raw-line-ledger) covers **every raw difference**, including declarations, visibility,
derives, names, constants, imports, removed methods, tests, helper code and proof instrumentation.
`scripts/wg/port_diff.sh` checks these rows before comparing executable functions under the
normalization below. Use `python3 scripts/wg/port_diff.py third_party/wg/gotatun-noise/src --show`
to see the original hunks and the separate token differences. Both checks require the pin.
Each tag on a function describes an adaptation in that function. The line ledger ties each hunk
to its applicable categories, including the tags of its enclosing item. Equality after normalization
can still involve substantive adaptations. This audit detects changes to the reviewed text.
It does not prove semantic equivalence. [Differential coverage and exclusions](verification-summary.md)
describe what was compared at runtime.

## Read as the same

Before it compares, `port_diff.py` rewrites both texts by the rules in its tables. Upstream's (`READINGS`): log lines removed; a packet in its
buffer as the message (`Packet<WgData>` as `WgData`) and its integers without `.get()`; `self[TimerName::X]` as `self.get(X)` and an assignment to
it as `self.set(X, ..)`; the ends of a range as fields; `\|p\| &p.x` as `self.timers.params.x`; `x_bytes += n` as a wrapping addition (upstream's
wraps in a release build and panics in a debug build); the lengths as numbers. The port's (`PORT_READINGS`): the host as a type argument and as the
last argument (`host`) removed.

## Kinds of change

| Tag | Change | Justification and limits |
|---|---|---|
| T1 | The clocks and the random source are a parameter, `host`; times are nanoseconds in a `u128` | Host parameters replace calls to the platform. `Duration` holds the same numbers exactly |
| T2 | Messages of `gotatun-packet` as plain structs, buffers as `Vec`s and arrays | The same fields and octets; the codec of the wire's octets is the host's |
| T3 | Closures, iterator chains, pattern guards and `if let` chains as loops, matches and values | The host supplies one MTU value per operation. Callback timing and side effects are outside the model. One queue poll does not imply that the caller drains the queue |
| T4 | Byte strings as numeric arrays, lengths as constants or literals | `mac1----` and `cookie--` in ASCII, 32-byte keys and 12-byte timestamps. The proof checks the port arrays against model values |
| T5 | Trait methods and derived code as inherent functions, `?` and `into` written out, a generic function per type | Static dispatch either way |
| T6 | A library's function or type behind the host's functions or a small type of the port | The [host contract](host-contract.md) says what they return |
| T7 | Internal replacement, clearing and expiry use explicit `free` calls | Verus disallows taking this lock in `Drop`. External teardown differs as described above. Live uniqueness does not imply release. |
| T8 | The atomics and the mutex inside a session as plain fields | Every caller has `&mut Tunn` |
| T9 | `expect`, `panic!` and `unreachable!` as code proved never to run; loops with a measure | The proof |
| T10 | Local preconditions | The key-pair assertion is required of the caller. The 65,535-octet bound on Outgoing is an additional caller premise. The upstream debug assertion checks that padding cannot shrink a packet |
| T11 | Contracts, proof blocks, tracked resources, journal calls and invariant checks | The proof state erases. Executable wrappers and bounded read loops such as `ring::fresh` remain in the source and have no protocol state effect |
| T12 | The estimate of the loss is not ported | Floating point; statistics only |
| T13 | The rate limiter is not ported | It judges `mac1` and `mac2` before the tunnel sees a message: the host's part |
| T14 | Module wiring, type parameters, item visibility, derives, signatures, attributes, formatting and comments | Expose fields to the coupling and tests. Debug and Display formatting, generic defaults, target-specific imports, visibility and optimization hints are outside the claim |
| T15 | Remove tracing | Diagnostics are unobserved |
| T16 | Omit upstream unit tests and the test setter | Separate test programs exercise upstream through its public API |
| T17 | Full index space | The nonreturning host call replaces indefinite search when all indices are occupied. No return or timing guarantee applies there |
| T18 | Case-only code | Module list, host traits, driver, proof clients and restated contracts. The driver executes the caller's operations and performs extra reads and lock acquisitions for the proof |

## Fixes

| Fix | Change and reason |
|---|---|
| F1 | The port skips the current slot in the eight-slot ring, even when empty. Otherwise storing a responder session there immediately enables transport sends before confirmation, violating [clause 4](findings.md). |

## Index history in the case driver

T11 and T18 cover the driver and caller additions. The driver returns the table it created
and a tracked receipt in addition to the tunnels, replies, trace and draw history.
The proof client in `published.rs` locks that table again and visits every journal page
without drawing a number or changing a reservation. These reads are outside the upstream
operations. The ghost authority and receipt erase. The returned table keeps an Arc alive
until the caller drops it. The lifetime boundary above still applies.

## Declarations

| Pin and corresponding port items | Tags | Audit |
|---|---|---|
| lib.rs 60–104, tunn.rs constants, TunnResult and Tunn | T2 T4 T6 T11 T13 T14 | Queue 256, ring 8, same result variants. Fields become public. Sessions and handshake carry the generator type. The limiter moves out. Journal and Turn track the trace and lock. |
| timers.rs 30–137, TimerName, TimerParams, Timers | T1 T5 T14 | Nine timer names retain their order. Durations use nanoseconds. Ranges store both endpoints. Copy replaces explicit cloning of plain fields. |
| handshake.rs 46–64, LABEL_MAC1, LABEL_COOKIE, ZERO_PRESHARED_KEY and initial hashes | T4 T11 T14 | The same label bytes, zero key and two initial arrays. `constants` ties them to the model. |
| handshake.rs 188–360, Tai64N, TimeStamper, NoiseParams, HandshakeInitSentState, HandshakeState, Handshake, Cookies, HalfHandshake | T1 T2 T6 T14 | Public fields, host clock and key types, indices parameterized by the table generator. The parser retains both result fields. |
| session.rs 28–69, limit, Session, bitmap constants and ReceivingKeyCounterValidator | T4 T6 T8 T11 T14 | The limit is checked against the model. The 128 words of 64 bits stay in order. Session mutation is exclusive. |
| index_table.rs 25–36, Table, Tokens, Page, Receipt, IndexTable, Index | T6 T7 T11 T14 | Named lock contents replace the tuple. Shared ownership stays in Arc. Public fields expose the index and table. Ghost tokens and pages record ownership and draws. The lock also guards the authority for the caller's history receipt. Membership is proved only for held indices. |
| psk.rs 17–18, PresharedKey | T6 T14 | Public plain 32-byte array with Clone and Copy. Wiping and restrictions on copying are lost. |
| errors.rs 14 onward, WireGuardError | T11 T14 | Same variants in order, no Debug derive. The view `why` relates refusal reasons to the model. |

## Changed functions and functions of the port alone

| Function | Tags | Note |
|---|---|---|
| `lib.rs: pad_to_x16` | T2, T3, T10 | The MTU as a value: the caller read it for this packet. |
| `lib.rs: Tunn::dangerously_handle_outgoing_packet` | T5 | Explicit dispatch and conversions. |
| `lib.rs: Tunn::decapsulate_with_session` | T3, T5, T8, T9 | The search of the ring takes the first slot with the index, as `find` does. |
| `lib.rs: Tunn::dequeue_packet` | T11 |  |
| `lib.rs: Tunn::drop_sessions` | T3, T7 | The loop that `clear_all` and `set_static_private` share. |
| `lib.rs: Tunn::encapsulate_with_session` | T2, T5, T8 | The length of the message gets a name before it is added to the counter. |
| `lib.rs: Tunn::format_handshake_initiation` | T2, T11 | `ring::fresh` reads eight slots and compares tracked ownership. No slot is changed. |
| `lib.rs: Tunn::handle_handshake_init` | T2, T5, T11 | `ring::fresh` as above. |
| `lib.rs: Tunn::handle_handshake_response` | T2, T5, T9 | The `expect` is proved never to fail. The length gets a name, as above. |
| `lib.rs: Tunn::handle_incoming_packet` | T3 |  |
| `lib.rs: Tunn::handle_outgoing_packet` | T3 | The MTU as a value. |
| `lib.rs: Tunn::new_with_rng` | T1, T5, T6, T11, T13 |  |
| `lib.rs: Tunn::next_queued_packet` | T3 | One step of the iterator that `get_queued_packets` returns. |
| `lib.rs: Tunn::next_session_slot` | F1 | At lines 365–368 the pin advances once. The port advances twice when the first candidate is current, preserving the send selection until an explicit switch. |
| `lib.rs: Tunn::put_session` | T7 |  |
| `lib.rs: Tunn::set_static_private` | T3, T7, T13 |  |
| `lib.rs: Tunn::stats` | T12 |  |
| `timers.rs: TimerName::idx` | T5 | `self as usize`. |
| `timers.rs: Timers::get` | T5 | `Index`. |
| `timers.rs: Timers::set` | T5 | `IndexMut`, where upstream only assigns through it. |
| `timers.rs: TimerParams as Default::default` | T5, T6 |  |
| `timers.rs: Timers::clear` | T3 |  |
| `timers.rs: Timers::new` | T1, T3, T5 |  |
| `timers.rs: Tunn::clear_all` | T3, T7 |  |
| `timers.rs: Tunn::persistent_keepalive` | T1, T3 |  |
| `timers.rs: Tunn::sample_timer` | T3, T6 | The host supplies a draw in the inclusive range. Uniformity is outside the proof. |
| `timers.rs: Tunn::set_persistent_keepalive` | T1, T3 |  |
| `timers.rs: Tunn::timer_tick` | T3 | An arm with a guard and the arm without it as one arm with an `if`. |
| `timers.rs: Tunn::update_session_timers` | T3, T7 |  |
| `timers.rs: Tunn::update_timers` | T3, T5, T13 | `if let .. && ..` as two `if`s. |
| `handshake.rs: aead_chacha20_open` | T2, T6 | Upstream decrypts in place; the host returns the text, which is copied. |
| `handshake.rs: aead_chacha20_seal` | T2, T6 | As above. |
| `handshake.rs: b2s_hash` | T6 |  |
| `handshake.rs: b2s_hmac` | T6 |  |
| `handshake.rs: b2s_hmac2` | T6 |  |
| `handshake.rs: b2s_keyed_mac_16` | T6 |  |
| `handshake.rs: parse_handshake_anon` | T2, T6 |  |
| `handshake.rs: Handshake::differs` | T11 | The contract preserves the executable fields. |
| `handshake.rs: Handshake::format_handshake_initiation` | T1, T2, T6, T7, T11 | Also returns the ghost reading of the clock. |
| `handshake.rs: Handshake::format_handshake_response` | T1, T2, T5, T6, T9, T11 | The `panic!` is proved never to run. |
| `handshake.rs: Handshake::init_mac1_and_mac2` | T2, T5 | For an initiation. |
| `handshake.rs: Handshake::init_mac1_and_mac2_resp` | T2, T5 | The same function for a response. |
| `handshake.rs: Handshake::new` | T5 | Explicit dispatch and conversions. |
| `handshake.rs: Handshake::receive_cookie_reply` | T2, T5, T6 |  |
| `handshake.rs: Handshake::receive_handshake_initialization` | T1, T2, T7 |  |
| `handshake.rs: Handshake::receive_handshake_response` | T1, T2, T3, T5, T7, T9 | An `unreachable!` is an error that the contract shows never to be returned. |
| `handshake.rs: Handshake::reset` | T7 |  |
| `handshake.rs: Handshake::set_expired` | T7 |  |
| `handshake.rs: Handshake::set_static_private` | T7 |  |
| `handshake.rs: HandshakeState::free` | T7 | Gives back the index of a handshake that is dropped. |
| `handshake.rs: NoiseParams::new` | T6 |  |
| `handshake.rs: NoiseParams::preshared_key_bytes` | T3 |  |
| `handshake.rs: NoiseParams::set_static_private` | T10 | The `assert_eq!` is a precondition. |
| `handshake.rs: Tai64N::parse` | T2, T6 | The argument has 12 octets by its type. |
| `handshake.rs: TimeStamper::new` | T1 |  |
| `handshake.rs: TimeStamper::stamp` | T1, T2 |  |
| `session.rs: ReceivingKeyCounterValidator::mark_did_receive` | T3 |  |
| `session.rs: Session::format_packet_data` | T2, T5, T6, T8 | Upstream encrypts in place in a buffer with room for the header and the tag. |
| `session.rs: Session::free` | T7 |  |
| `session.rs: Session::new` | T5, T6, T8 |  |
| `session.rs: Session::receive_packet_data` | T2, T5, T6, T8 | As above. |
| `session.rs: Session::receiving_counter_mark` | T8 |  |
| `session.rs: Session::receiving_counter_quick_check` | T8 |  |
| `index_table.rs: IndexTable::free_index` | T6, T11 |  |
| `index_table.rs: IndexTable::from_rng` | T6, T11 | Also returns the tracked pages and a receipt for the generator's initial history. Both erase. |
| `index_table.rs: IndexTable::in_use` | T6, T11 |  |
| `index_table.rs: IndexTable::new_index` | T6, T9, T11, T17 | Upstream looks for ever when all 2^32 indices are in use; the port stops the program there. |
| `index_table.rs: Index::differs` | T11 | The contract preserves the executable fields. |
| `index_table.rs: Index::free` | T7 | Internal calls only. No implicit invocation on destruction. |
| `psk.rs: PresharedKey::as_bytes` | T6 |  |
| `psk.rs: PresharedKey::new` | T6 | A plain array for upstream's storage (`secret.rs`), which overwrites its octets when it is dropped. |
| `ring.rs` | T11 | `fresh` visits all eight slots and calls `Index::differs` for occupied slots. The remaining functions are specifications and proofs. |
| `bytes.rs` | T2, T6 | Octets of integers, nonces, `mem::replace` and `constant_time_eq`, each verified against its meaning. |
| `packet.rs` | T2 | The messages of `gotatun-packet` as their fields. The codec of the octets is the host's. |
| `time.rs` | T1 | `Duration` and `Instant` as nanoseconds; `RangeInclusive` as its ends. |
| `x25519.rs` | T6 | `x25519_dalek`'s types over the host's functions. |
| `lock.rs` | T6, T11 | `std::sync::Mutex` over vstd's lock. The guard's `Drop` is `unlock`. A ghost token says whether the thread holds the lock: `lock` asks that it does not, and each function that locks shows that it does not at its end. |

## Equal after normalization

| Function | Tags | Audit |
|---|---|---|
| `lib.rs: Tunn::handle_cookie_reply` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `lib.rs: Tunn::handle_data` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `lib.rs: Tunn::is_expired` | T11, T14 | Signature, attributes or proof. |
| `lib.rs: Tunn::preshared_key` | T11, T14 | Signature, attributes or proof. |
| `lib.rs: Tunn::queue_packet` | T11, T14 | Signature, attributes or proof. |
| `lib.rs: Tunn::reset` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `lib.rs: Tunn::set_current_session` | T11, T14 | Signature, attributes or proof. |
| `lib.rs: Tunn::set_preshared_key` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `lib.rs: Tunn::update_rekey_timeout` | T3 | Pass the range by value in place of a selector closure. |
| `timers.rs: Timers::dangerously_set_params` | T11, T14 | Signature, attributes or proof. |
| `timers.rs: Timers::is_initiator` | T11, T14 | Signature, attributes or proof. |
| `timers.rs: Timers::now` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `timers.rs: Tunn::dangerously_set_timer_params` | T11, T14 | Signature, attributes or proof. |
| `timers.rs: Tunn::has_active_session` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `timers.rs: Tunn::time_since_last_handshake` | T1, T11, T14 | Host supplied explicitly, signature and proof. |
| `timers.rs: Tunn::timer_params` | T11, T14 | Signature, attributes or proof. |
| `timers.rs: Tunn::timer_tick_session_established` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Handshake::clear_cookie` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Handshake::has_cookie` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Handshake::is_expired` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Handshake::is_in_progress` | T11, T14 | Same match. Visibility and proof of the attempted state change the text. |
| `handshake.rs: Handshake::preshared_key` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Handshake::set_preshared_key` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Handshake::timer` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: NoiseParams::preshared_key` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: NoiseParams::set_preshared_key` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Tai64N::after` | T11, T14 | Signature, attributes or proof. |
| `handshake.rs: Tai64N::zero` | T11, T14 | Signature, attributes or proof. |
| `session.rs: ReceivingKeyCounterValidator::check_bit` | T11, T14 | Signature, attributes or proof. |
| `session.rs: ReceivingKeyCounterValidator::clear_bit` | T11, T14 | Signature, attributes or proof. |
| `session.rs: ReceivingKeyCounterValidator::clear_word` | T11, T14 | Signature, attributes or proof. |
| `session.rs: ReceivingKeyCounterValidator::set_bit` | T11, T14 | Signature, attributes or proof. |
| `session.rs: ReceivingKeyCounterValidator::will_accept` | T11, T14 | Signature, attributes or proof. |
| `session.rs: ReceivingKeyCounterValidator as Default::default` | T5 | Inherent method with the same zero state. |
| `index_table.rs: Index::value` | T11, T14 | Signature, attributes or proof. |
| `index_table.rs: IndexTable::next_id` | T11, T14 | Signature, attributes or proof. |
| `index_table.rs: IndexTable as Clone::clone` | T5 | Inherent method retains the same Arc. |

## Not ported

| Function | | Reason |
|---|---|---|
| `lib.rs: Tunn::estimate_loss` | not ported | T12: the loss estimate, in floating point. |
| `lib.rs: Tunn::get_queued_packets` | not ported | See `next_queued_packet`. |
| `lib.rs: Tunn::new` | not ported | `new_with_rng` with the system's generator. |
| `lib.rs: TunnResult as From<WireGuardError>::from` | not ported | Written out where it is used (T5). |
| `timers.rs: Timers as Index<TimerName>::index` | not ported | See `get`. |
| `timers.rs: Timers as IndexMut<TimerName>::index_mut` | not ported | See `set`. |
| `handshake.rs: aead_chacha20_open_inner` | not ported | Behind the host's `open` (T6). |
| `handshake.rs: aead_chacha20_seal_inner` | not ported | Behind the host's `seal` (T6). |
| `handshake.rs: b2s_keyed_mac_16_2` | not ported | The rate limiter's (T13). |
| `handshake.rs: b2s_mac_24` | not ported | The rate limiter's (T13). |
| `handshake.rs: HandshakeInitSentState as fmt::Debug::fmt` | not ported | Debug output. |
| `handshake.rs: NoiseParams as fmt::Debug::fmt` | not ported | Debug output. |
| `session.rs: Session::current_packet_cnt` | not ported | Only `estimate_loss` uses it (T12). |
| `session.rs: Session as fmt::Debug::fmt` | not ported | Debug output. |
| `session.rs: Session::set_sending_key_counter` | not ported | For tests only. |
| `index_table.rs: Index as Drop::drop` | not ported | External destruction retains the reservation in a surviving table (T7). |
| `index_table.rs: Index as fmt::Display::fmt` | not ported | Display output. |
| `index_table.rs: Index as fmt::Debug::fmt` | not ported | Debug output. |
| `index_table.rs: IndexTable::from_os_rng` | not ported | `from_rng` with the system's generator. |
| `psk.rs: PresharedKey::copy_from` | not ported | A constructor of the caller's. |
| `psk.rs: PresharedKey as fmt::Debug::fmt` | not ported | Debug output. |
| `psk.rs: PresharedKey as From<[u8; 32]>::from` | not ported | A constructor of the caller's. |
| `psk.rs: PresharedKey::take_from` | not ported | A constructor of the caller's, that wipes its argument. |

## Raw line ledger

Each H row gives the file, upstream range, port range, first 20 hexadecimal digits of
SHA-256 of the two raw blocks separated by a zero byte and the tags for those lines.
Ranges use one-based `start+count`. A zero count marks an insertion or deletion.
`lib.rs` maps to `tunn.rs`. For an added file the upstream range is always `1+0`.
The checker splits added files at executable function headers and verifies each range
independently. It also checks the deleted declarations of `estimate_loss` and
`current_packet_cnt` for T12 and `Index::drop` for T7. An edited hunk requires review even
when the normalized body still matches.

| Hunk file, ranges and digest | Change tags |
|---|---|
| H lib.rs 12+49 12+28 d1708d33b1e93d579b78 | [port, T14] [port, T13] [port, T6] |
| H lib.rs 62+1 41+1 4739d624c42efd47bf13 | [port, T14] |
| H lib.rs 65+1 44+1 4de3003abba92d8162bf | [port, T2] [port, T14] |
| H lib.rs 77+6 56+0 335aa3dc24749fe3acc2 | [port, T14] [port, T5] |
| H lib.rs 84+1 57+2 9d7813bad53a7a4d8ba9 | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 86+1 60+1 fc00e2779f7f8ac18c5d | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 88+1 62+1 5a6bc534711b26367402 | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 90+1 64+1 bc0d580a13a03f10554a | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 93+1 67+1 0fbb7f4f48be95dae6aa | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 95+1 69+1 e5cc4ccf1f3e146773e6 | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 98+4 72+3 abe7855e9a0e447a2601 | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 103+4 76+411 45d2f495f084a3458af7 | [port, T2] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 108+1 488+3 be640bb77c2f9397e2fc | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] |
| H lib.rs 113+4 495+21 89d417c91a6af8d7029f | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] |
| H lib.rs 118+0 517+1 50f746930eba49d25457 | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] |
| H lib.rs 119+0 519+1 044c24f1bb51dcc663d7 | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] |
| H lib.rs 120+34 521+9 e9b345db2bb774bbab37 | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] [port, T14] |
| H lib.rs 156+3 532+2 95d2f85badc078b841e8 | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] |
| H lib.rs 160+1 535+23 9b7c8337826d471787f1 | [port, T1] [port, T5] [port, T6] [port, T11] [port, T13] |
| H lib.rs 164+1 561+5 77edf48f09faa56d5489 | [port, T11] [port, T14] |
| H lib.rs 173+3 574+20 63eb119c681ad0b74b43 | [port, T1] [port, T11] [port, T14] |
| H lib.rs 179+1 597+3 98476b3c4cf9795b3bb4 | [port, T3] [port, T7] [port, T11] [port, T13] |
| H lib.rs 183+3 603+8 40d7b355b6c0b2f6ff6b | [port, T3] [port, T7] [port, T10] [port, T11] [port, T13] |
| H lib.rs 187+3 612+29 f416dacc1151b0c107c1 | [port, T3] [port, T7] [port, T11] [port, T13] |
| H lib.rs 200+1 651+9 6438263bfa15ae308f93 | [port, T1] [port, T11] [port, T14] |
| H lib.rs 202+0 661+7 4b8c586eecddad29ec38 | [port, T1] [port, T11] [port, T14] |
| H lib.rs 205+1 671+5 c29a6e5cd4f55df5da6c | [port, T11] [port, T14] |
| H lib.rs 219+2 689+2 481e8a84ccd976ca7e23 | [port, T3] |
| H lib.rs 223+2 693+13 84368141c7325ae11b56 | [port, T3] [port, T10] [port, T11] |
| H lib.rs 226+1 707+1 9baaf297d1a0cbb5c637 | [port, T3] [port, T11] |
| H lib.rs 237+3 718+14 883785f04c5cc64e41cf | [port, T5] [port, T11] [port, T3] |
| H lib.rs 242+1 734+3 307e1f63dbb5e61bf0ec | [port, T5] [port, T11] [port, T3] |
| H lib.rs 244+1 738+6 ac8bfad3c9fe15a8361a | [port, T5] [port, T11] [port, T3] |
| H lib.rs 253+1 752+12 64f7bc9a82d0e7877038 | [port, T2] [port, T5] [port, T8] [port, T11] [port, T3] |
| H lib.rs 255+1 765+3 e6c3b3fed2b7fa7c6329 | [port, T2] [port, T5] [port, T8] [port, T11] |
| H lib.rs 257+2 769+9 1ad89b4ac2d61447fb8e | [port, T2] [port, T5] [port, T8] [port, T11] |
| H lib.rs 261+3 780+15 ffa88c45eadc49930044 | [port, T2] [port, T5] [port, T8] [port, T11] |
| H lib.rs 273+11 804+42 4bf35b1af0fdcfde2556 | [port, T2] [port, T3] [port, T5] [port, T11] |
| H lib.rs 285+7 847+26 1c04ad147c921d5df03b | [port, T2] [port, T5] [port, T11] [port, T15] |
| H lib.rs 295+0 876+1 a81ac760330bbef2a5f5 | [port, T2] [port, T5] [port, T11] |
| H lib.rs 297+2 879+2 e5a8c072048f19f2376d | [port, T2] [port, T5] [port, T11] |
| H lib.rs 301+6 883+29 ae269de7db1d5fd0bd05 | [port, T2] [port, T5] [port, T9] [port, T11] |
| H lib.rs 308+17 913+18 f5c76d3783c8893dd3f5 | [port, T2] [port, T5] [port, T9] [port, T11] [port, T15] |
| H lib.rs 326+0 932+1 b8c511dd979faeef515f | [port, T2] [port, T5] [port, T9] [port, T11] |
| H lib.rs 327+0 934+1 a81ac760330bbef2a5f5 | [port, T2] [port, T5] [port, T9] [port, T11] |
| H lib.rs 329+1 937+1 41df8ada4536c9fd9dfe | [port, T2] [port, T5] [port, T9] |
| H lib.rs 333+11 941+38 3d07088625204e7f1ebb | [port, T1] [port, T2] [port, T5] [port, T9] [port, T11] [port, T14] [port, T15] |
| H lib.rs 349+1 984+10 a3b50920ae7ae7b9f3d7 | [port, T11] [port, T14] |
| H lib.rs 360+1 1004+0 2923c2b01397664298a1 | [port, T15] |
| H lib.rs 365+2 1008+8 2950a4044cd297c3e809 | [fix F1] [port, T11] |
| H lib.rs 368+0 1017+4 250deacc94a447d9f443 | [fix F1] |
| H lib.rs 373+4 1026+11 34c1e52b0ecc91d1ab0a | [port, T7] [port, T11] |
| H lib.rs 381+3 1041+11 151aae5f9c1dfc191a99 | [port, T1] [port, T11] [port, T14] |
| H lib.rs 385+1 1053+5 60758a8cc2176ecb0a44 | [port, T1] [port, T11] [port, T14] |
| H lib.rs 396+1 1068+3 81533d9ae50b18e40d9e | [port, T3] [port, T5] [port, T8] [port, T9] [port, T11] |
| H lib.rs 398+3 1072+12 c97517aea5ffee09ae94 | [port, T3] [port, T5] [port, T8] [port, T9] [port, T11] |
| H lib.rs 404+12 1087+33 76dc052e976b967e9dc8 | [port, T3] [port, T5] [port, T8] [port, T9] [port, T11] [port, T15] |
| H lib.rs 419+2 1123+14 23dd18ea7dbe3b1e6257 | [port, T3] [port, T5] [port, T8] [port, T9] [port, T11] |
| H lib.rs 429+1 1145+3 aeb0b65dc9f852d2e148 | [port, T2] [port, T11] |
| H lib.rs 432+1 1150+20 e78c4c6a18f7d3a95e4a | [port, T2] [port, T11] |
| H lib.rs 434+0 1171+1 18294e7373da9f3083ae | [port, T2] [port, T11] |
| H lib.rs 438+2 1176+13 f6fe5e8b7ce50b1fe5b1 | [port, T2] [port, T11] |
| H lib.rs 443+2 1192+5 b98e5c74952895754df0 | [port, T2] [port, T11] [port, T15] |
| H lib.rs 447+3 1199+3 1f140af001490b3d71c5 | [port, T2] [port, T11] |
| H lib.rs 452+1 1204+17 646ccd86026681dde481 | [port, T2] [port, T11] |
| H lib.rs 458+6 1226+12 265e32207c6f4356bf51 | [port, T3] [port, T11] |
| H lib.rs 465+6 1239+27 c03e70b31b1aaf1d0b7f | [port, T3] [port, T11] |
| H lib.rs 474+1 1269+12 e98913f6c7f6abee5c50 | [port, T11] [port, T14] |
| H lib.rs 479+34 1285+23 ea559e5215ca586510d8 | [port, T11] [port, T12] [port, T14] |
| H lib.rs 516+1 1311+1 f43b3eaaa78147a68200 | [port, T14] |
| H lib.rs 519+2 1314+9 3a9a1c23fc29607a7c60 | [port, T11] [port, T12] |
| H lib.rs 523+1 1325+0 5df2540b4ad6d7eb8120 | [port, T14] [port, T12] |
| H lib.rs 526+1 1327+1 c0355230e9e38ca953dd | [port, T12] |
| H lib.rs 539+1 1340+6 4e45d1efc4eaebfaf7fd | [port, T2] [port, T3] [port, T10] [port, T11] |
| H lib.rs 541+0 1347+1 d28a892ae412165aa731 | [port, T2] [port, T3] [port, T10] [port, T11] |
| H lib.rs 545+5 1352+1 4890fd2e2b2874e91563 | [port, T15] [port, T3] [port, T5] |
| H lib.rs 552+1 1355+1 aa57cc0946db9d54518d | [port, T14] [port, T3] [port, T6] |
| H lib.rs 555+2 1358+2 b3412201a91afdb6f58c | [port, T11] [port, T10] [port, T2] |
| H lib.rs 561+0 1364+201 5378c6e0a6531f022d3e | [port, T11] [port, T14] |
| H lib.rs 561+750 1565+0 e6fea84bfe2aca3da3a2 | [port, T14] [port, T16] |
| H timers.rs 12+1 12+5 2b1207a638c270f178b8 | [port, T14] |
| H timers.rs 14+15 18+13 f39af709f22ed8127322 | [port, T14] |
| H timers.rs 30+9 32+11 15e3f30ad0d2e25e5e3b | [port, T1] [port, T5] [port, T14] |
| H timers.rs 50+1 54+1 a17a61ec24eed6ae590b | [port, T5] [port, T14] |
| H timers.rs 52+1 56+1 c4f3df034be51c9c6ced | [port, T5] [port, T14] |
| H timers.rs 58+4 62+23 bace895c4ef5a59b46bf | [port, T5] [port, T11] [port, T14] |
| H timers.rs 73+1 96+2 0be381369b47dde484a2 | [port, T1] [port, T5] [port, T14] |
| H timers.rs 79+1 103+1 55cea5d3b1bb226afdd0 | [port, T1] [port, T5] [port, T14] |
| H timers.rs 84+1 108+1 5b7647da47defbafc442 | [port, T1] [port, T5] [port, T14] |
| H timers.rs 88+1 112+1 4e4ed5d01bcdca5d1907 | [port, T1] [port, T5] [port, T14] |
| H timers.rs 92+5 116+6 4e5ef8191e9e7110e29d | [port, T1] [port, T5] [port, T11] [port, T14] |
| H timers.rs 98+10 123+21 334f5200c08dfceca1d7 | [port, T1] [port, T5] [port, T6] [port, T11] [port, T14] |
| H timers.rs 110+1 146+1 82fc0fc021a5434f9e56 | [port, T1] [port, T14] |
| H timers.rs 112+3 148+3 fbd0beef8c6202c0fe51 | [port, T1] [port, T14] |
| H timers.rs 117+1 153+1 29718140c44f1aa24906 | [port, T1] [port, T14] |
| H timers.rs 119+3 155+3 372e0e71d822b4b80102 | [port, T1] [port, T14] |
| H timers.rs 123+1 159+1 928b77f89e9472f1dea5 | [port, T1] [port, T14] |
| H timers.rs 126+1 162+1 8f3af3227dc9fe5ced5b | [port, T1] [port, T14] |
| H timers.rs 129+1 165+1 75cd63d18a5e3ed9fe41 | [port, T1] [port, T14] |
| H timers.rs 132+1 168+1 77968d92f84095bd4bc6 | [port, T1] [port, T14] |
| H timers.rs 135+1 171+6 a7d2261af8b6cdd1461b | [port, T1] [port, T11] [port, T14] |
| H timers.rs 139+4 180+61 1b2905378a2c170d91fc | [port, T1] [port, T3] [port, T5] [port, T11] |
| H timers.rs 145+5 243+5 10e1a7c5df79dd85164b | [port, T1] [port, T3] [port, T5] |
| H timers.rs 153+4 251+4 1d2f8bc46a54148d3574 | [port, T1] [port, T3] [port, T5] |
| H timers.rs 165+5 263+10 1121ab9045e67eb161ed | [port, T11] [port, T14] |
| H timers.rs 173+0 276+1 1ba89791a562d06b702f | [port, T11] [port, T14] |
| H timers.rs 179+4 283+16 df3071e3933a5bf47d57 | [port, T3] [port, T11] |
| H timers.rs 187+1 303+1 0eea847351e6e0cc52c1 | [port, T3] |
| H timers.rs 193+2 309+5 02f35b41dbae662d9d70 | [port, T1] [port, T11] [port, T14] |
| H timers.rs 196+21 315+64 208ec344c9c77f97c994 | [port, T1] [port, T3] [port, T11] [port, T14] |
| H timers.rs 225+4 387+4 ade77fb477afdb928921 | [port, T3] [port, T5] |
| H timers.rs 234+1 396+0 7597b1a536d4ba3bc549 | [port, T14] [port, T3] [port, T5] |
| H timers.rs 241+4 402+4 ba216dc9bef358adec5e | [port, T3] [port, T5] |
| H timers.rs 250+1 411+1 311635cd7b03bb66e9ee | [port, T3] [port, T5] |
| H timers.rs 254+0 415+1 b1aa2393fafe58bfc6de | [port, T3] [port, T6] [port, T5] |
| H timers.rs 256+4 418+5 fd1fc9d8a16705493471 | [port, T3] [port, T6] [port, T11] [port, T5] |
| H timers.rs 261+1 424+1 8a76d974b13883470645 | [port, T3] [port, T6] [port, T5] |
| H timers.rs 263+5 426+5 cd02fa34687d5f535b81 | [port, T3] [port, T6] [port, T11] [port, T14] [port, T5] |
| H timers.rs 272+1 435+10 b3132ca68a709805c208 | [port, T11] [port, T14] [port, T5] |
| H timers.rs 274+1 446+3 74a6df71864b14219da8 | [port, T11] [port, T14] [port, T5] |
| H timers.rs 276+1 450+2 cecac4995d9f48e00809 | [port, T11] [port, T14] [port, T3] [port, T5] |
| H timers.rs 281+4 456+11 eb4cc109fe11da2dbd17 | [port, T3] [port, T7] [port, T11] [port, T5] |
| H timers.rs 288+8 470+28 7cd0025e13b11380fb86 | [port, T3] [port, T7] [port, T11] [port, T5] |
| H timers.rs 298+6 500+17 00596ebd284aa05b755b | [port, T3] [port, T7] [port, T11] [port, T15] [port, T5] |
| H timers.rs 312+1 525+30 91f458cad50f2b226337 | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 316+2 558+0 e83387c50211f22ea7e7 | [port, T14] [port, T13] [port, T5] |
| H timers.rs 320+2 560+11 3bfa52e4df41db0607ab | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 324+0 573+8 bf58967fe5e68f23665e | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 326+4 583+4 8ac5b31ff980db22b8fe | [port, T3] [port, T5] [port, T13] |
| H timers.rs 334+0 591+7 75ffcf4fce701b49a39d | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 339+1 603+1 ad58c0b5fa0d2203c421 | [port, T3] [port, T5] [port, T13] |
| H timers.rs 343+0 607+3 efbd42dc4bcd80873ec0 | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 347+3 614+8 4042a247b5acb3823d6f | [port, T3] [port, T5] [port, T11] [port, T13] [port, T15] |
| H timers.rs 360+3 632+8 0a6fa84bf0bb2559c754 | [port, T3] [port, T5] [port, T11] [port, T13] [port, T15] |
| H timers.rs 366+1 643+1 46b8876b8fb0b0294d99 | [port, T3] [port, T5] [port, T13] [port, T1] |
| H timers.rs 371+1 648+0 6564b91b2b383871dbf5 | [port, T15] [port, T5] |
| H timers.rs 384+1 660+0 20563d1137e149dae2c6 | [port, T15] [port, T5] |
| H timers.rs 396+5 671+0 4698f7a4589720b73f48 | [port, T15] [port, T5] |
| H timers.rs 408+6 678+6 f98b79466f881d932059 | [port, T3] [port, T5] [port, T11] [port, T13] [port, T15] |
| H timers.rs 420+6 690+6 3c0c94f1f6da3bf31f58 | [port, T3] [port, T5] [port, T11] [port, T13] [port, T15] |
| H timers.rs 429+12 699+22 34d73fe5b67871409902 | [port, T3] [port, T5] [port, T11] [port, T13] [port, T15] |
| H timers.rs 444+1 724+4 8b1d3ac527a43e0967ce | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 448+5 731+15 be488681744662f1242b | [port, T3] [port, T5] [port, T11] [port, T13] |
| H timers.rs 459+1 752+7 38e4d697d1eca4650bd8 | [port, T1] [port, T11] [port, T14] [port, T5] |
| H timers.rs 461+3 760+3 01fbf3bbdded996a1939 | [port, T1] [port, T11] [port, T14] [port, T5] |
| H timers.rs 472+2 771+13 bea657d9c5331e7ec056 | [port, T1] [port, T11] [port, T14] [port, T5] |
| H timers.rs 476+1 786+1 19fc843581fa86a03f52 | [port, T1] [port, T11] [port, T14] [port, T5] |
| H timers.rs 484+5 794+14 a5361f40b2f1032c5e05 | [port, T1] [port, T3] [port, T11] [port, T5] |
| H timers.rs 492+1 811+4 899c7446a9293fe9251b | [port, T11] [port, T14] [port, T5] |
| H timers.rs 499+1 821+6 7add3e11d5c26e72eec6 | [port, T11] [port, T14] [port, T5] |
| H timers.rs 501+0 828+4 790c1f43c48f072c0d8f | [port, T11] [port, T14] [port, T5] |
| H timers.rs 506+1 837+8 44b6a2de5964ea1f0ed7 | [port, T1] [port, T3] [port, T11] [port, T5] |
| H timers.rs 508+3 846+4 38567fc8cecaa606d127 | [port, T1] [port, T3] [port, T5] |
| H timers.rs 514+1 853+1 76851378640e22ec7a99 | [port, T1] [port, T3] [port, T5] |
| H timers.rs 516+4 855+10 ba465eab949ba89ef3c6 | [port, T1] [port, T3] [port, T11] |
| H handshake.rs 12+38 12+19 cc78587519223d00af64 | [port, T4] [port, T14] [port, T6] |
| H handshake.rs 51+1 32+8 b54bcf9eea8e68e6dc68 | [port, T4] [port, T11] |
| H handshake.rs 54+1 42+2 9486b15086ad787a59a5 | [port, T4] [port, T14] |
| H handshake.rs 60+1 49+2 d296d632ee5e000e74e5 | [port, T4] [port, T14] |
| H handshake.rs 65+87 55+53 fd9728ed13257fed7c8c | [port, T2] [port, T6] [port, T11] [port, T14] [port, T13] |
| H handshake.rs 155+6 111+13 68a19b7d1437c4f9d158 | [port, T2] [port, T6] [port, T11] |
| H handshake.rs 164+24 127+0 5cb26bf37782051fe842 | [port, T14] [port, T2] [port, T6] |
| H handshake.rs 189+6 128+6 a05bb8d13c7b6093e73b | [port, T14] |
| H handshake.rs 196+3 135+4 1f7887a4740ca2c234ff | [port, T1] [port, T14] |
| H handshake.rs 202+0 142+5 6f631f04a792bf5100e5 | [port, T11] |
| H handshake.rs 203+1 148+6 62c482ae76bbe2a0fda9 | [port, T1] [port, T11] |
| H handshake.rs 205+4 155+2 455a155ba3638d21c980 | [port, T1] |
| H handshake.rs 213+1 161+5 ee885af10c8e1d438fc1 | [port, T1] [port, T2] [port, T11] |
| H handshake.rs 217+3 169+10 ecd3bd1b705a1f55fca6 | [port, T1] [port, T2] [port, T11] |
| H handshake.rs 225+0 184+3 d820accb57d1639b4dd6 | [port, T11] |
| H handshake.rs 226+1 188+4 984e7b09b0620cc88a76 | [port, T11] [port, T14] |
| H handshake.rs 231+8 196+14 8eb55631a76e34441cb9 | [port, T2] [port, T6] [port, T11] |
| H handshake.rs 241+8 212+2 af951207cc284e4cafb3 | [port, T2] [port, T6] |
| H handshake.rs 253+1 218+4 c521c7058214d263dc16 | [port, T11] [port, T14] |
| H handshake.rs 259+1 227+2 72ef969cc76017906874 | [port, T6] [port, T14] |
| H handshake.rs 261+1 230+1 2eb945f9374fdd33ebeb | [port, T6] [port, T14] |
| H handshake.rs 263+1 232+1 76305ec661b2d4c683e5 | [port, T6] [port, T14] |
| H handshake.rs 265+1 234+1 94b28a5839afdc0557ce | [port, T6] [port, T14] |
| H handshake.rs 267+1 236+1 49137fca849a1f9b02ae | [port, T6] [port, T14] |
| H handshake.rs 269+1 238+1 8c5d3d343eee38a54b0c | [port, T6] [port, T14] |
| H handshake.rs 271+38 240+14 ff8aa02269fa07efbac5 | [port, T1] [port, T6] [port, T14] |
| H handshake.rs 312+1 257+1 6f976361cb3c703131b0 | [port, T6] [port, T14] |
| H handshake.rs 315+2 260+2 7c8404fac739f169b262 | [port, T6] [port, T14] |
| H handshake.rs 324+0 269+30 3227c5fe7b790e2de385 | [port, T7] [port, T11] [port, T14] |
| H handshake.rs 327+2 302+3 3ad7ec09c90da15510b1 | [port, T6] [port, T14] |
| H handshake.rs 330+1 306+1 4c7c6654866fa2030b19 | [port, T6] [port, T14] |
| H handshake.rs 333+1 309+1 fbe17eb2e5dad52eecf2 | [port, T6] [port, T14] |
| H handshake.rs 335+2 311+2 6742b9f63d03bd88b819 | [port, T6] [port, T14] |
| H handshake.rs 338+1 314+1 926177f24be4541f0759 | [port, T6] [port, T14] |
| H handshake.rs 340+12 316+40 193b1290d34463199c2c | [port, T6] [port, T11] [port, T14] |
| H handshake.rs 356+0 360+1 1111871498c08936ff61 | [port, T14] |
| H handshake.rs 371+1 376+2 e5c920683bef6f934908 | [port, T2] [port, T6] [port, T14] |
| H handshake.rs 375+2 381+8 e303b12cea5c2c74d672 | [port, T2] [port, T6] [port, T11] |
| H handshake.rs 381+1 393+1 9cf98b9b1f3affbcd397 | [port, T2] [port, T6] |
| H handshake.rs 383+1 395+1 6f43d629744a81d26d61 | [port, T2] [port, T6] |
| H handshake.rs 385+1 397+2 7e475dfad4807f6339b5 | [port, T2] [port, T6] [port, T11] |
| H handshake.rs 388+2 401+2 9352676d7dd0aaa0a90f | [port, T2] [port, T6] |
| H handshake.rs 393+2 406+3 47186eb9a47a708b2721 | [port, T2] [port, T6] [port, T11] |
| H handshake.rs 396+1 410+1 402b3e72da90b536afb5 | [port, T2] [port, T6] |
| H handshake.rs 398+3 412+3 711b40e3d37e4fb5be8a | [port, T2] [port, T6] |
| H handshake.rs 402+1 416+1 633441f6f9a96d8ea4ee | [port, T2] [port, T6] |
| H handshake.rs 406+1 420+1 80eedd51d364a8ea3c6b | [port, T2] [port, T6] |
| H handshake.rs 417+0 431+13 c4ee9ad30a150e1eed8f | [port, T11] |
| H handshake.rs 418+1 445+2 cb11e16c3e80a50c41ea | [port, T6] |
| H handshake.rs 423+4 451+12 a40fe5e3c7b960f0adcd | [port, T6] [port, T11] |
| H handshake.rs 439+1 475+3 368d454c56c653e1eb71 | [port, T10] [port, T11] |
| H handshake.rs 443+5 481+4 972bcfa516464a87ec1a | [port, T10] [port, T11] |
| H handshake.rs 451+4 488+8 2672a4c927fff1e63e10 | [port, T10] [port, T11] [port, T14] |
| H handshake.rs 458+1 499+4 446107b06f4ec77c14fe | [port, T11] [port, T14] |
| H handshake.rs 462+10 506+73 35f0e074279eae862035 | [port, T3] [port, T5] [port, T11] [port, T14] |
| H handshake.rs 475+1 582+1 9f428d5318a3f026012f | [port, T5] [port, T6] |
| H handshake.rs 477+2 584+14 c41d86160127cc60925b | [port, T5] [port, T11] |
| H handshake.rs 491+2 610+2 ed84ef075459ae38e73b | [port, T5] [port, T1] |
| H handshake.rs 497+1 616+5 727979945580262cc14e | [port, T11] [port, T14] |
| H handshake.rs 501+1 624+4 529f419cfa3e1ba7baeb | [port, T11] [port, T14] |
| H handshake.rs 508+3 634+10 3154487b84b343550edf | [port, T7] [port, T11] |
| H handshake.rs 514+6 647+16 d08ba7a392521d5691c5 | [port, T7] [port, T11] [port, T14] |
| H handshake.rs 523+1 666+4 52af85369a88d395cbbf | [port, T11] [port, T14] |
| H handshake.rs 527+1 673+7 bcac964ab98450939951 | [port, T11] [port, T14] |
| H handshake.rs 531+1 683+2 c763f86db998d7f6c19e | [port, T7] |
| H handshake.rs 535+2 688+11 a829d9753372162e0fa6 | [port, T7] [port, T11] |
| H handshake.rs 538+2 700+2 ba69f522bb234f4a59c4 | [port, T7] [port, T11] |
| H handshake.rs 546+1 708+9 6283ae1908bcb14d45fd | [port, T11] [port, T14] |
| H handshake.rs 551+1 721+4 2facbcb77c697ef591ad | [port, T11] [port, T14] |
| H handshake.rs 555+1 728+31 990b9b1b2d86afc7b63e | [port, T1] [port, T2] [port, T7] [port, T11] [port, T6] |
| H handshake.rs 557+2 760+16 92d0d8aba5070de6458b | [port, T1] [port, T2] [port, T7] [port, T11] [port, T6] |
| H handshake.rs 563+1 780+1 526a59db9b6f60491568 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 567+1 784+1 fdff666f7b4d9148b6a6 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 569+1 786+2 cfb453a87ddc2b73e9cf | [port, T1] [port, T2] [port, T7] [port, T11] [port, T6] |
| H handshake.rs 572+2 790+2 6aeeb0840af4fc455f4e | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 580+2 798+3 4bdfe426ebdd8f7e1ce2 | [port, T1] [port, T2] [port, T7] [port, T11] [port, T6] |
| H handshake.rs 583+1 802+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 585+3 804+3 df3e74eec82814a10022 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 589+1 808+1 a22435f38694b92f5481 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 593+1 812+1 334890cd5eedf5bbdae9 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 605+1 824+2 b77de03f023c7f073dd8 | [port, T1] [port, T2] [port, T7] [port, T11] [port, T6] |
| H handshake.rs 607+1 827+1 3424180669538a2a5c3b | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 609+1 829+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 611+1 831+1 aa5ad5ed5bb3d979a1b4 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 613+2 833+2 437a69e89bae0f267c65 | [port, T1] [port, T2] [port, T7] [port, T6] |
| H handshake.rs 624+3 844+7 148334497e212aca56a4 | [port, T1] [port, T2] [port, T7] [port, T11] [port, T6] |
| H handshake.rs 632+8 856+11 f02970b3e2a3451f0648 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 642+1 869+15 9ef0b22044e2dc5ab261 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 644+2 885+0 cf7754626072d6633282 | [port, T14] [port, T3] [port, T6] |
| H handshake.rs 647+1 886+2 5971d7a2242f927614ef | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 650+0 890+2 e1b64363fd57af96444e | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 653+1 895+1 3be798cbb4ffb4c764be | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 656+1 898+2 aade92307dbc6fbca07d | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 658+1 901+1 2ea96cdb6d4dcbae543c | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 660+1 903+1 2434e49ad392b413c750 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 664+2 907+3 d67c5ba6e8006e6732e4 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 667+1 911+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 669+1 913+2 47adf73f9aac32998ae0 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 671+1 916+1 c5a27eb4eb364a8cb7ac | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 674+2 919+2 0b9f9e64e0eee0c3e9f7 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 678+1 923+2 b58b3916bfa3158639cc | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 680+1 926+1 6d2e990ec67f51ede076 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 682+1 928+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 684+1 930+1 acde971c67fcb8ffde4f | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 686+1 932+1 a22db8343eb9c027133a | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 688+1 934+1 24440ad141d054084907 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 690+4 936+1 8f6441d12e666b57ca3b | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 703+6 946+8 3e2612ca45b611652940 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T11] [port, T6] |
| H handshake.rs 711+8 956+6 467ebb22e2a0d5e9a7dd | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 720+6 963+1 41756b7813843a8e2429 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 727+0 965+3 02492193137183a0f4d6 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 730+1 971+1 f2f1ef5674db6c6c9a53 | [port, T1] [port, T2] [port, T3] [port, T5] [port, T7] [port, T9] [port, T6] |
| H handshake.rs 736+1 977+12 65dac29ffee744dbd8ae | [port, T2] [port, T5] [port, T6] [port, T11] |
| H handshake.rs 739+1 991+11 202b5a12736d7d0cf3ed | [port, T2] [port, T5] [port, T6] [port, T11] |
| H handshake.rs 752+5 1014+5 001a937b87ca9cdb8e23 | [port, T2] [port, T5] [port, T6] |
| H handshake.rs 758+8 1020+6 3c733b65f4a20102cf37 | [port, T2] [port, T5] [port, T6] |
| H handshake.rs 771+1 1031+11 543f9ea2da6da55d4a19 | [port, T2] [port, T5] [port, T11] [port, T6] |
| H handshake.rs 773+1 1043+1 decb313ffc3be63fdef9 | [port, T2] [port, T5] [port, T6] |
| H handshake.rs 776+2 1046+2 de4852529006fcd6a8e0 | [port, T2] [port, T5] [port, T6] |
| H handshake.rs 781+0 1051+1 c0ae114d61586f09c935 | [port, T2] [port, T5] [port, T11] [port, T6] |
| H handshake.rs 783+4 1054+46 20ecfa850fedc7806e11 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 789+1 1102+2 a1f60dfa202138e5b944 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 796+1 1110+1 142783ef697f0c3041cc | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 798+1 1112+2 71fee5cf7483558a6ff1 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 802+1 1117+1 b16bf8dc036acf1bf054 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 804+3 1119+1 f43d1fa22bd572b379c2 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 808+1 1121+2 198faa32c13a1c078076 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 811+2 1125+2 6e16886c09c2311207cb | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 816+2 1130+3 3ad064a3abc3a9eb4b0e | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 819+1 1134+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 821+1 1136+1 aa5ad5ed5bb3d979a1b4 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 823+2 1138+2 2c025e4324373610909d | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 831+1 1146+2 1f7e0314aa9e4773f857 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 833+1 1149+1 3424180669538a2a5c3b | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 835+1 1151+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 837+1 1153+1 aa5ad5ed5bb3d979a1b4 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 839+3 1155+4 0d11effa325f761c694a | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 848+4 1165+4 58ffe7e30cb0a638a520 | [port, T1] [port, T2] [port, T6] [port, T7] [port, T11] |
| H handshake.rs 861+8 1178+29 73a9867e63ac0dade4a9 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T7] [port, T9] [port, T11] |
| H handshake.rs 877+1 1215+1 185c5080e98aa54f2b7d | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 882+2 1220+3 706d0114eaecc4fd9122 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 890+1 1229+1 37121471c0ce07ecce71 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 896+1 1235+2 ed5e3335a5c7528d13c7 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 898+1 1238+1 b716af56c2ab345b47ee | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 900+1 1240+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 902+2 1242+3 f291eaa6148254853eaa | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 905+1 1246+2 4eb2ff6324d45bfc7bf8 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 907+1 1249+1 29666cdf60a5e9bac98b | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 909+3 1251+3 861ad1f0667b00ceb463 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 914+1 1256+2 b58b3916bfa3158639cc | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 916+1 1259+1 6d2e990ec67f51ede076 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 918+1 1261+1 4fce40980e37dad149b1 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 920+1 1263+1 acde971c67fcb8ffde4f | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 922+1 1265+1 a22db8343eb9c027133a | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 924+1 1267+1 24440ad141d054084907 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 926+1 1269+1 08fab28d089c8e607d7a | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 936+12 1279+12 36712b9255b3f7989754 | [port, T1] [port, T2] [port, T5] [port, T6] [port, T9] [port, T11] |
| H handshake.rs 948+58 1291+0 6464d51bc99aa94e024f | [port, T14] [port, T16] |
| H session.rs 12+15 12+12 cde3c0a0472581427af8 | [port, T14] [port, T6] [port, T8] |
| H session.rs 32+20 29+17 1ace955178bd373856f2 | [port, T6] [port, T8] [port, T11] [port, T14] |
| H session.rs 55+1 49+2 4868d3665a4dbffe1a5a | [port, T14] |
| H session.rs 57+5 52+5 6e44e5e1449be5b95e51 | [port, T4] [port, T14] |
| H session.rs 64+1 59+1 c27fb029bcf997990228 | [port, T4] [port, T14] |
| H session.rs 66+6 61+69 399976c87836a9604cf1 | [port, T4] [port, T5] [port, T11] [port, T14] |
| H session.rs 73+0 131+1 eca8a5666bc94a47913f | [port, T5] [port, T11] |
| H session.rs 76+8 135+10 d8210feb7c9344cfa2ab | [port, T5] [port, T11] [port, T14] |
| H session.rs 88+4 149+16 ed279ff9628db0a3670d | [port, T11] [port, T14] |
| H session.rs 96+0 169+8 f904b7da957fea472004 | [port, T11] [port, T14] |
| H session.rs 99+2 180+6 1babc7d6311aaec388ee | [port, T11] [port, T14] |
| H session.rs 104+0 189+8 e4e74ad6e7ed7535f4c1 | [port, T11] [port, T14] |
| H session.rs 107+2 200+4 824cd004924a23e563f3 | [port, T11] [port, T14] |
| H session.rs 112+0 207+1 b672d31758775ea11b82 | [port, T11] [port, T14] |
| H session.rs 116+2 212+8 8578b1cbbf10d22c7b9e | [port, T11] [port, T14] |
| H session.rs 135+2 237+14 24848257ceba34fc99bb | [port, T3] [port, T11] |
| H session.rs 159+3 273+7 60a72214816633c82891 | [port, T3] [port, T11] |
| H session.rs 164+1 282+6 7d705d23a597313f32be | [port, T3] [port, T11] |
| H session.rs 166+0 289+1 3d5ab99b45f8658dbd1b | [port, T3] [port, T11] |
| H session.rs 167+0 291+1 43b023a39bd4c2bd8997 | [port, T3] [port, T11] |
| H session.rs 169+1 294+6 01cf686d39e560636553 | [port, T3] [port, T11] |
| H session.rs 171+0 301+1 3d5ab99b45f8658dbd1b | [port, T3] [port, T11] |
| H session.rs 172+0 303+4 79ce8c5882427e6f81ae | [port, T3] [port, T11] |
| H session.rs 174+1 309+6 1e67c3a3911f00a575f4 | [port, T3] [port, T11] |
| H session.rs 176+0 316+1 3d5ab99b45f8658dbd1b | [port, T3] [port, T11] |
| H session.rs 177+0 318+1 43b023a39bd4c2bd8997 | [port, T3] [port, T11] |
| H session.rs 184+3 326+114 379570f2379f15d3c055 | [port, T5] [port, T6] [port, T8] [port, T11] [port, T14] |
| H session.rs 188+1 441+1 12ce0602a041b838d298 | [port, T5] [port, T6] [port, T8] |
| H session.rs 192+1 445+5 8281a9e7b3932c0b43b2 | [port, T5] [port, T6] [port, T8] [port, T11] |
| H session.rs 196+6 453+4 14d210a7a7a0d5834390 | [port, T5] [port, T6] [port, T8] |
| H session.rs 206+3 461+9 8353ffb9a5729b456d32 | [port, T8] [port, T11] |
| H session.rs 212+3 473+9 e5511209971e95b75f8c | [port, T8] [port, T11] |
| H session.rs 216+1 483+1 2fc59a79f00f1229889c | [port, T8] |
| H session.rs 221+7 488+0 e857d5c8d7351c7add86 | [port, T14] [port, T16] |
| H session.rs 233+1 493+10 f036d480d5f1ab3493da | [port, T2] [port, T5] [port, T6] [port, T8] [port, T11] |
| H session.rs 236+1 505+1 8cb6c10bc03966527182 | [port, T2] [port, T5] [port, T6] [port, T8] |
| H session.rs 239+11 508+2 e31cc83d6db4d539e17e | [port, T2] [port, T5] [port, T6] [port, T8] |
| H session.rs 252+31 512+8 1acf2dc7ccb77f7c37ca | [port, T2] [port, T5] [port, T6] [port, T8] |
| H session.rs 286+5 523+14 c8f8d197e5720ec360eb | [port, T2] [port, T5] [port, T6] [port, T8] [port, T11] |
| H session.rs 294+1 540+1 b8b0e6dd205514965f52 | [port, T2] [port, T5] [port, T6] [port, T8] |
| H session.rs 302+21 548+11 2972dc238ce882f6ebce | [port, T2] [port, T5] [port, T6] [port, T8] [port, T11] |
| H session.rs 325+1 561+1 f779917235ca99486258 | [port, T2] [port, T5] [port, T6] [port, T8] [port, T11] |
| H session.rs 329+7 565+11 4132fa6089835c87595b | [port, T7] [port, T11] [port, T12] |
| H session.rs 336+95 576+0 37e4dfcd8c4b21ca08bb | [port, T14] [port, T16] |
| H index_table.rs 9+0 9+1 cc148992303ea4a383c5 | [port, T14] |
| H index_table.rs 11+3 12+0 06d9a817a9d71c1e26f5 | [port, T14] |
| H index_table.rs 15+5 13+81 c1f5c946f3b35ac6074d | [port, T6] [port, T11] [port, T14] |
| H index_table.rs 24+7 98+6 0def3ccde6c6e2bcd70c | [port, T6] [port, T7] [port, T14] |
| H index_table.rs 33+9 106+13 4e72d23348e2145ddaa9 | [port, T7] [port, T11] [port, T14] |
| H index_table.rs 44+3 121+11 5fbadb383f84fcad3d6e | [port, T6] [port, T7] [port, T9] [port, T11] [port, T17] |
| H index_table.rs 50+3 135+23 9024ea869fb7011caa2e | [port, T6] [port, T9] [port, T11] [port, T17] |
| H index_table.rs 56+0 161+1 6d722646030d92024e27 | [port, T6] [port, T9] [port, T11] [port, T17] |
| H index_table.rs 58+0 164+2 47c2f495a008f6ca982d | [port, T6] [port, T9] [port, T11] [port, T17] |
| H index_table.rs 62+1 170+6 8447665160fad48d4fad | [port, T11] [port, T14] |
| H index_table.rs 67+14 180+15 cf7f6f49e1ddbf69a8a5 | [port, T6] [port, T11] [port, T14] |
| H index_table.rs 82+14 196+82 f97e062b0a0e436ecf73 | [port, T5] [port, T6] [port, T11] [port, T14] |
| H index_table.rs 100+1 282+5 118f5bf1771193275f9b | [port, T11] [port, T14] |
| H index_table.rs 102+1 288+4 6da71c87730649be3e81 | [port, T11] [port, T14] |
| H index_table.rs 105+20 294+24 49df11cbd19bcd490cd4 | [port, T7] [port, T11] [port, T14] |
| H index_table.rs 125+56 318+0 5d3e1dad636ec1f38e12 | [port, T14] [port, T16] |
| H psk.rs 9+0 9+1 cc148992303ea4a383c5 | [port, T14] |
| H psk.rs 11+4 12+4 a19b90c1ab0ab5660915 | [port, T14] [port, T6] |
| H psk.rs 17+2 18+5 d654e170999611a79e5a | [port, T6] [port, T11] [port, T14] |
| H psk.rs 22+24 26+5 8e5bf843068d16976b9c | [port, T6] [port, T11] |
| H psk.rs 49+20 34+9 609bb78045e2fa454b6c | [port, T6] [port, T11] [port, T14] |
| H psk.rs 69+13 43+0 f36d4b8957828cd3eebe | [port, T14] [port, T16] |
| H errors.rs 12+0 12+5 3aceb2653b066913a125 | [port, T14] |
| H errors.rs 14+1 19+1 85a825313aa03a125ab6 | [port, T14] |
| H errors.rs 49+0 54+19 d23a162f6e3222eee42f | [port, T11] [port, T14] |
| H bytes.rs 1+0 1+9 dffabe991d50066b6c89 | [port, T2] [port, T6] [port, T14] |
| H bytes.rs 1+0 10+9 78a2aafbcba574a1d0da | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 19+14 19b03c368469782f20ba | [port, T2] [port, T6] [port, T11] [port, T14] |
| H bytes.rs 1+0 33+14 748f2ef85c14956af10f | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 47+10 c6c4f52988f811c3f708 | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 57+6 0fce09543140d636613e | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 63+6 30d92974dc673fa2ecce | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 69+14 d1707a7d562baa36d1a9 | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 83+35 d4483a28ecd5f2719a83 | [port, T2] [port, T6] [port, T11] |
| H bytes.rs 1+0 118+16 9a51f4fe51c6b7344a3a | [port, T2] [port, T6] [port, T11] [port, T14] |
| H packet.rs 1+0 1+27 ef24ecde66b5820fc7e0 | [port, T2] [port, T11] [port, T14] |
| H packet.rs 1+0 28+6 b7c134b1632d1ecd768d | [port, T2] [port, T11] |
| H packet.rs 1+0 34+6 55025eedec9c5b553235 | [port, T2] [port, T11] |
| H packet.rs 1+0 40+80 618208d1931995eb7211 | [port, T2] [port, T11] [port, T14] |
| H packet.rs 1+0 120+7 ee239ce646d664062c6f | [port, T2] [port, T11] |
| H packet.rs 1+0 127+8 f6055f24f86f26ac263b | [port, T2] [port, T11] |
| H packet.rs 1+0 135+9 31325f316abd0a3afb91 | [port, T2] [port, T11] [port, T14] |
| H packet.rs 1+0 144+12 e55edd0be62936447dfd | [port, T2] [port, T11] |
| H packet.rs 1+0 156+14 1beeb134c65a0efea5f8 | [port, T2] [port, T11] |
| H packet.rs 1+0 170+12 a57487eebba853c0ff60 | [port, T2] [port, T11] [port, T14] |
| H packet.rs 1+0 182+9 2552ceb4fa11b477194a | [port, T2] [port, T11] |
| H packet.rs 1+0 191+13 e553534202bf50c4634e | [port, T2] [port, T11] |
| H packet.rs 1+0 204+10 93dc706d74ebe9bcaf67 | [port, T2] [port, T11] |
| H time.rs 1+0 1+10 608adcdeffc715ec46a5 | [port, T1] [port, T14] |
| H time.rs 1+0 11+6 2f0add5cb76fd7e0eccc | [port, T1] [port, T11] |
| H time.rs 1+0 17+10 eba620bb479e17d9fc2d | [port, T1] [port, T11] [port, T14] |
| H time.rs 1+0 27+6 99deeb3bc54072510872 | [port, T1] [port, T11] |
| H time.rs 1+0 33+6 5557886a94420639fa7e | [port, T1] [port, T11] |
| H time.rs 1+0 39+7 beb74e55e70582ec429c | [port, T1] [port, T11] |
| H time.rs 1+0 46+17 1d658bab5a2d527ce2c2 | [port, T1] [port, T11] [port, T14] |
| H x25519.rs 1+0 1+30 8f05641aa5ac40ffdb53 | [port, T6] [port, T11] [port, T14] |
| H x25519.rs 1+0 31+6 e549e6adaddee232f7a2 | [port, T6] [port, T11] |
| H x25519.rs 1+0 37+8 abab90b7170d6942aa85 | [port, T6] [port, T11] [port, T14] |
| H x25519.rs 1+0 45+6 c8c93c03678a401152a7 | [port, T6] [port, T11] |
| H x25519.rs 1+0 51+8 9dcb74d1eb8efbdbd880 | [port, T6] [port, T11] [port, T14] |
| H x25519.rs 1+0 59+8 5977c8f5eb6a8c3f7241 | [port, T6] [port, T11] |
| H lock.rs 1+0 1+36 5578889786d82857cdfd | [port, T6] [port, T11] [port, T14] |
| H lock.rs 1+0 37+8 923d6da8f18d7e56715a | [port, T6] [port, T11] |
| H lock.rs 1+0 45+14 5936375dffdf0df4d82e | [port, T6] [port, T11] [port, T14] |
| H lock.rs 1+0 59+20 0427439ccd9dff0cb43e | [port, T6] [port, T11] |
| H ring.rs 1+0 1+290 a6536331407920915d61 | [port, T11] [port, T14] |
| H ring.rs 1+0 291+17 6ec6ddb76d3eca79b8ab | [port, T11] |
| H host.rs 1+0 1+27 a62895ef3edfde501312 | [port, T11] [port, T14] [port, T18] |
| H host.rs 1+0 28+6 deaee21256f0caf89aa6 | [port, T11] [port, T18] |
| H host.rs 1+0 34+6 244cce5050b0a5a121a4 | [port, T11] [port, T18] |
| H host.rs 1+0 40+6 6f5cb51c87c715bc622e | [port, T11] [port, T18] |
| H host.rs 1+0 46+3 3a899b1e808a72cfee47 | [port, T11] [port, T18] |
| H host.rs 1+0 49+3 ca89127fe0e644b1d1a0 | [port, T11] [port, T18] |
| H host.rs 1+0 52+3 41f664b9c1a7614b7855 | [port, T11] [port, T18] |
| H host.rs 1+0 55+3 a824c7a933b9cb05887d | [port, T11] [port, T18] |
| H host.rs 1+0 58+3 f20ac8d5f72bb7766cbc | [port, T11] [port, T18] |
| H host.rs 1+0 61+4 630a5ebbb48e38de518d | [port, T11] [port, T18] |
| H host.rs 1+0 65+3 0e4251020fa0c6ef4db0 | [port, T11] [port, T18] |
| H host.rs 1+0 68+7 001a3a77b8cfd23d85fe | [port, T11] [port, T18] |
| H host.rs 1+0 75+14 80fe4185213311069435 | [port, T11] [port, T14] [port, T18] |
| H host.rs 1+0 89+6 d3c4852a2e9324616663 | [port, T11] [port, T18] |
| H host.rs 1+0 95+5 ed0238b7cc53b4e6704a | [port, T11] [port, T18] |
| H host.rs 1+0 100+6 8eaf8b7d8f253f2bd17c | [port, T11] [port, T18] |
| H journal.rs 1+0 1+148 79b43afecd63e4e1136e | [port, T11] [port, T14] |
| H journal.rs 1+0 149+18 b5a6cdd95c586bd784cb | [port, T11] |
| H journal.rs 1+0 167+15 00624018bfaee38349f1 | [port, T11] |
| H journal.rs 1+0 182+15 1b7146199cebe9100b16 | [port, T11] |
| H journal.rs 1+0 197+197 63d3ddf2c24727e0d526 | [port, T11] [port, T14] |
| H notes.rs 1+0 1+195 fdd063c993026be338ec | [port, T11] [port, T14] |
| H run.rs 1+0 1+220 04e9bc71b6586bd783ed | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 221+15 59e4d04ffab237ad60c2 | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 236+40 8eced0331288d18f2d52 | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 276+22 af31b7eba61a499be02f | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 298+253 1ee4494c792cc6b30055 | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 551+32 f28b81a551c87a5f0a64 | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 583+57 eecc30b0188f95ecdf6f | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 640+65 033eed9de7ded684afca | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 705+75 15afe5d86b7b22a799af | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 780+72 b93294e1faa75671f239 | [port, T11] [port, T14] [port, T18] |
| H run.rs 1+0 852+58 6be5ed879531032676b4 | [port, T11] [port, T18] |
| H exec_bridge.rs 1+0 1+39 05620f41557db55c7040 | [port, T11] [port, T14] [port, T18] |
| H exec_bridge.rs 1+0 40+38 24044dcab5e5c28d9b3a | [port, T11] [port, T14] [port, T18] |
| H published.rs 1+0 1+923 a1380987844ec94abdfd | [port, T11] [port, T14] [port, T18] |
| H published.rs 1+0 924+28 2f66976ef04cc6eea6b5 | [port, T11] [port, T14] [port, T18] |
| H published.rs 1+0 952+158 39125f9bb6482a9d09f6 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 1+46 e10d2e3c158c0026d4e2 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 47+4 b2ebc8875ff1414ccada | [port, T11] [port, T18] |
| H contracts.rs 1+0 51+4 0910642053e3c48a22cd | [port, T11] [port, T18] |
| H contracts.rs 1+0 55+3 f869a73aad106ab4345b | [port, T11] [port, T18] |
| H contracts.rs 1+0 58+1 a5aa2fe9c478e8ca72c3 | [port, T11] [port, T18] |
| H contracts.rs 1+0 59+1 71ecab272b0d1a55962c | [port, T11] [port, T18] |
| H contracts.rs 1+0 60+1 89a2ed187defe67ff3f9 | [port, T11] [port, T18] |
| H contracts.rs 1+0 61+1 433897ae674279bcd1e9 | [port, T11] [port, T18] |
| H contracts.rs 1+0 62+1 eac2a38b7f3411a500a7 | [port, T11] [port, T18] |
| H contracts.rs 1+0 63+1 19b56970d7b4a127cecf | [port, T11] [port, T18] |
| H contracts.rs 1+0 64+2 80f9613b26a672f2f151 | [port, T11] [port, T18] |
| H contracts.rs 1+0 66+4 287e6850f364b6d60e89 | [port, T11] [port, T18] |
| H contracts.rs 1+0 70+13 82710f7a24df2c207914 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 83+1 5a1889655b4bda3a4f52 | [port, T18] |
| H contracts.rs 1+0 84+1 2e280dcef065edc6da09 | [port, T18] |
| H contracts.rs 1+0 85+1 f959ee2a8ded6a4ce305 | [port, T18] |
| H contracts.rs 1+0 86+1 85079bb2bb70aba50567 | [port, T18] |
| H contracts.rs 1+0 87+1 fdeda80ce0672d4c17eb | [port, T18] |
| H contracts.rs 1+0 88+1 4db57d8e6fd028c71e7b | [port, T18] |
| H contracts.rs 1+0 89+1 0694e9f45fd2024b837f | [port, T18] |
| H contracts.rs 1+0 90+1 617643ff29b62320d276 | [port, T18] |
| H contracts.rs 1+0 91+1 664cc96f803ba176861d | [port, T18] |
| H contracts.rs 1+0 92+1 b4768cd8996f871c0ea9 | [port, T18] |
| H contracts.rs 1+0 93+1 b4ace145208aaf7c03a1 | [port, T18] |
| H contracts.rs 1+0 94+10 fc462ea8e3edbedc84ea | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 104+1 0c216b34a514bb1855e7 | [port, T18] |
| H contracts.rs 1+0 105+1 ec479e8854a6f79d097f | [port, T18] |
| H contracts.rs 1+0 106+1 649a3ca236d34cded068 | [port, T18] |
| H contracts.rs 1+0 107+1 a9b7816c08231bb3ab3d | [port, T18] |
| H contracts.rs 1+0 108+1 3bc4844e536615204fec | [port, T18] |
| H contracts.rs 1+0 109+1 2db0d59ccb9256108016 | [port, T18] |
| H contracts.rs 1+0 110+1 bf9f91986662159e3c35 | [port, T18] |
| H contracts.rs 1+0 111+1 aca1bc515aa60474df9d | [port, T18] |
| H contracts.rs 1+0 112+1 faebd0c96cf0c8a15f39 | [port, T18] |
| H contracts.rs 1+0 113+1 e855ce7dd5c396a5e110 | [port, T18] |
| H contracts.rs 1+0 114+1 1c2db78d28d9df1a64c3 | [port, T18] |
| H contracts.rs 1+0 115+7 b64867129a4fdfc1db63 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 122+4 6cbbba5d572cb18d1a32 | [port, T11] [port, T18] |
| H contracts.rs 1+0 126+3 3733fabba04b10a1528d | [port, T11] [port, T18] |
| H contracts.rs 1+0 129+9 b28c8d6a95ead17be3e9 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 138+8 18ca6bc35c0441c7c4f3 | [port, T11] [port, T18] |
| H contracts.rs 1+0 146+1 0ed59da0260dfd749069 | [port, T18] |
| H contracts.rs 1+0 147+7 cddfa3553724debf8e94 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 154+8 e48d79b63cbc1d4860f6 | [port, T11] [port, T18] |
| H contracts.rs 1+0 162+1 fcbb5efe803f5acbf84e | [port, T18] |
| H contracts.rs 1+0 163+29 20c847f7ff7d649aad42 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 192+19 78b52f31753a60a01357 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 211+21 f369a5e397c75e97754f | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 232+10 7b0b2886090e9c04f1c8 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 242+24 385bbbee76943098ebd0 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 266+12 351866733b362bc8a9f4 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 278+14 de7d26c1bebff4abc5a0 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 292+11 d5d966a73b2a227a45be | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 303+7 2e5db644c23ccd9592de | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 310+9 1e8720f55da284d90240 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 319+9 78bc8179b5e39ec01faf | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 328+12 5e1afc71abde4038a217 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 340+18 9a7362f67ad975e6a291 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 358+8 f2f04cad77dfbf42031e | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 366+10 afd01ef89fea240171a2 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 376+17 9971e92a8a49c65ad442 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 393+10 4daf1f49f69eaa7234cc | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 403+14 575f35f03f392e75f441 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 417+10 621edddb5eb0e3f59ac3 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 427+20 8c1074ad538bbcf2f99c | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 447+7 bba3a59bf7525e503c22 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 454+8 4cc95e513f570867119b | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 462+7 bd813cdd0c17c898cb86 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 469+7 de52145b2be60c286ca3 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 476+16 ea981f9b4eef002863fb | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 492+8 2622be4c4adfedbf24c5 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 500+7 f9fd89af8e46e2d142c2 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 507+7 92d4ce0483ec78c10ae6 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 514+12 4567916154bc060d5dac | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 526+14 d3859217e7ef29225154 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 540+7 30015f56f215a1e16610 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 547+11 292869697a384ab24fc0 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 558+26 ecae60cb0d5100a37aad | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 584+13 dd999d98f8800c864337 | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 597+8 0c5ab307cf6cef40628e | [port, T11] [port, T14] [port, T18] |
| H contracts.rs 1+0 605+8 483a0ecc25b7239cd60f | [port, T11] [port, T14] [port, T18] |
| H definitions.rs 1+0 1+877 e47b12cf8d4901f09146 | [port, T11] [port, T18] |
| H mod.rs 1+0 1+22 8a4c3881eb1a3aa94748 | [port, T14] [port, T18] |
