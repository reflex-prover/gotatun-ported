# GotaTun: host contract

What the port leaves to others. The messages, their order and the caller's calls are arbitrary, unless a row says otherwise.

| Provider | Contract | Checked by |
|---|---|---|
| The network | Nothing | |
| The steady clock (`Host::now`) | Readings across tunnels are nondecreasing and below 2^61 seconds. The host counts reads in `looks`. | Assumed of the clock adapter |
| The wall clock (`Host::system_time`) | A time at or after the Unix epoch, below 2^61 seconds. It may go back between two instances. The host keeps the list of its readings (`dates`), which the claim speaks of | |
| **Running the timers** | The theorem assumes no minimum update rate. Session age uses the timer clock. Without updates, a key can remain usable beyond 180 seconds of wall time | |
| The random source (`random_secret`) | Gives 32 octets. That they are fresh and secret is not used by the claim, but WireGuard's security rests on it | |
| The random source (`Rng`) | Indices: it does not draw for ever only from those in use, while one is free. The list of what it gave (`rolled`) is what the claim speaks of; that the numbers are random is not used by the claim. Jitter: a value within the range | |
| The lock of the index table (`std::sync::Mutex`) | It keeps what it guards, and a thread that waits gets it when the others give it back. No thread panics while it holds it, so it is never poisoned | [lock.rs](../../../src/ports/wg/lock.rs) and `surface/lock.txt`; vstd's `RwLock` |
| All 2^32 indices in use | `Rng::exhausted` cannot return. Upstream keeps searching | |
| The cryptographic functions | Each is a function of its arguments: BLAKE2s, HMAC, X25519, ChaCha20Poly1305 and XChaCha20Poly1305. Sealing adds 16 octets, and opening removes them. That what is sealed opens again is *not* assumed | `diff.sh`: interoperability and successful opening and sealing lengths. Ghost histories and generator progress are proof assumptions, outside the runtime checks |
| The codec | A message's fields are its octets, by the layout of 5.4; the reserved octets are zero | `diff.sh`, through the conversions |
| The rate limiter | `mac1`, and `mac2` under load, are checked before a message gets to the tunnel | |
| The device shares one table | Routing is a device responsibility. The theorem accepts any existing tunnel as the target | The driver proves that all returned tunnels share the returned table ID. The caller checks the generator history against the locked table in `read_back`. |
| Owner lifetime | The driver keeps every tunnel until return. For correspondence, stop using a table when a caller drops a standalone index or returned tunnel. A surviving port table retains those reservations, changing queries and future allocations. | T7 in the [ledger](port-audit.md) and the paired teardown checks |
| The device: calls | `Op::Outgoing` has at most 65,535 octets. This bound does not apply to `Raw` or `Incoming`. The host supplies the MTU as a value. The driver makes one complete call at a time on an existing tunnel. Access to the lock relies on Turn and the checked lock implementation | premise of the theorem; Rust |
| The caller | `Unsent` gives a raw packet back: it was not sent and does not wait | |
| Allocation | Succeeds | |

[contracts.rs](../../../src/ports/wg/contracts.rs) writes the contracts of `Host` and `Rng` out a second time, so that none can promise more
unseen.

**Threads.** The claim is about calls one after another, in any order. The device calls different tunnels from different threads; what they
share is the table behind its lock. The proof establishes live index separation in the sequential driver. It does not cover concurrent device schedules.

**Not ported:** the rate limiter, the estimate of the loss, `Debug` output, logging, and the wiping of keys from memory (`zeroize`): the claim is
silent on what stays in memory.
