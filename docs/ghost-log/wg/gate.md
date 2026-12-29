# GotaTun: gate

Run from a reflex checkout with this repository mounted at `cases/gotatun-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/wg/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; `gates.py` (below); Verus on the whole case; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifests; `audit-surface.md` is current | `check.log` |
| `scripts/wg/negative_controls.py --evidence FILE` | Verus and `gates.py` must reject 492 changes in `controls.py` and `wrong_ports.py` with the diagnostics in `expected.json`. Verus must accept the alternative F1 fix on the whole harness. | `controls.log`, `negative-controls.txt` |
| `scripts/wg/diff.sh` | Compare tunnel replies and queries in 20,000 random runs, R1–13, direct entries and shared-table operations. Check the known T7 differences on external teardown separately. Host-only replies are counted separately | `diff.log` |
| `scripts/wg/port_diff.sh` | Check the raw line ledger for every hunk, then normalized functions, traits, helpers and tag definitions in `port-audit.md` | `port_diff.log` |
| `scripts/wg/recovery.sh` | Unmodified upstream passes R1–R13 and exhibits both [F1 cases](recovery-paths.md#f1-on-upstream-alone) | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

The port's `Host` contracts refer to eight uninterpreted functions declared in the WireGuard specification.
The first manifest check covers all of `src`, including the port, its harness and the mounted specification.
[The port manifest](../../../src/ports/wg/surface/trusted.txt) names the corresponding checks in `diff.sh`.
An extra trusted item anywhere in those sources fails the check. The second check covers the
[specification alone](../../../src/protocol/WireGuard/trusted.txt). Both count the same eight declarations.

`scripts/wg/gates.py` reads the text of the port for what Verus has nothing to say of:

1. The host's traits, `Host` and `Rng`, extend nothing and have no function with a body. Such a function could hand anything out, in no log.
2. `lock.rs` is `surface/lock.txt` but for its comments, and vstd's lock is used nowhere else. What the lock asks of a caller could be dropped there, or the lock
   not be given back, and everything would still verify.
3. The direct constructor paths in all Rust files under `src` must match two inventories by file,
   spelling and count. `surface/ghost-sites.txt` lists one log, two empty histories and two I/O records
   in the journal constructor. `surface/token-sites.txt` lists the empty set, blank map and
   generator observation in the index table, the Turn literal in the lock and the three
   calls to Turn::begin in the tunnel constructor, driver and independent caller.
   Declarations do not count.
   The scan balances nested type arguments and ignores whitespace. It is a text check and does
   not resolve aliases. Three controls insert extra histories and a second nested map constructor.
4. Every public function is called in `contracts.rs` or `published.rs`, where its contract is said again, by its type and name (`Tunn::reset(t, ..)`). Every
   public constant is named there.
5. The port uses nothing of the standard libraries or of vstd that the script does not list, and no other macros or attributes: nothing that prints or writes
   past the host, and no function that is excused from showing that it ends. Of Verus's attributes it uses three: `trigger`, `spinoff_prover`, and `opaque`, which
   hides a definition from the solver until a proof reveals it and so can only make less provable.
6. What the port consists of is `surface/api.txt`: the fields of every type and their types, the constants, what is derived or implemented for a type, and the
   signature of every public function. There is no global variable.
7. The text is one that these rules can read: no block comments and no strings, each item begins a line, and a function is public for all or for the port only.

Review all changes to the two inventories and `surface/api.txt` after running `gates.py --write`.
The control runner compares every primary diagnostic with `expected.json`, including the kind,
file, line and source text of the mutated copy and the column for Verus. It separately checks the
failed obligation count. One obligation can have multiple diagnostics.

`diff.sh` counts skipped calls and truncated runs where F1 can affect the comparison.
The [summary](verification-summary.md) also identifies excluded queries. The paired direct
checks cover the receive limit. Upstream can set its sending counter only in its own unit tests.
