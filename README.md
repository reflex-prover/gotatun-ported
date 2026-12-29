# GotaTun's WireGuard session layer, ported for ReFlex

The GotaTun case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of [`gotatun-noise` at 5cd41ce4](https://github.com/mullvad/gotatun/tree/5cd41ce414c4bfb805f58f29cebc8f2eac9e73ee/gotatun-noise/src),
  the crate that keeps WireGuard's handshakes, sessions and timers in GotaTun;
- a model of one end of a WireGuard tunnel, with [code-derived choices](docs/ghost-log/wg/spec.md#choices) identified alongside the paper's rules;
- the proofs, scripts and evidence.

**What is verified.** The sequential driver accepts arbitrary decoded messages and calls on existing tunnels. Only `Op::Outgoing` is bounded to 65,535 octets. Under the [host contract](docs/ghost-log/wg/host-contract.md),
- a receive counter is accepted at most once within a session and never at or above Reject-After-Messages,
- transmitted counters strictly increase within each session and stay below that limit,
- accepted initiation timestamps strictly increase within one tunnel instance,
- responder transport sends require local confirmation by accepted transport data,
- each live receiver index has at most one owner across all tunnels at each call boundary,
- the complete draw history and allocation positions agree with the returned table and each tunnel's journal page,
- the opening settings match setup and later settings follow the caller's choices,
- a refused decoded message preserves all executable fields of the tunnel,
- no session older than 180 seconds is used, by the clock of the last run of the timers.

**What is not.** Outgoing timestamps can repeat. Only nondecrease is proved. Nothing says when a handshake is tried again or a
session is renewed. The 90-second retry budget is `source: code`. An explicit send while
trying keeps the old start time, unlike the reset in §6.4. The cryptography is eight functions without a definition, so neither secrecy nor peer authentication is claimed.
The claim applies to the port with [F1](docs/ghost-log/wg/findings.md) corrected. Upstream can send transport data on an unconfirmed responder session.
The specification has not been reviewed by a person.
The driver keeps every tunnel through return. External teardown differs from upstream.
Dropping a standalone index or returned tunnel leaves its reservations in a surviving port
table, affecting queries and later allocations. See [T7](docs/ghost-log/wg/port-audit.md)
and the full claim in [HANDOFF.md](HANDOFF.md).

Start with the [case documentation](docs/ghost-log/wg/README.md).

## Verify

This repository is a submodule of reflex at `cases/gotatun-ported`. The proofs use ReFlex's framework (`src/protocol/ghost_log_*.rs`) and
its review tools from the reflex checkout around them, so run everything from there. Use the latest stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
git clone --recurse-submodules https://github.com/reflex-prover/reflex
cd reflex
export VERUS_BIN=/path/to/verus
cases/gotatun-ported/scripts/wg/check.sh
cases/gotatun-ported/scripts/wg/diff.sh
cases/gotatun-ported/scripts/wg/port_diff.sh
cases/gotatun-ported/scripts/wg/recovery.sh
python3 cases/gotatun-ported/scripts/wg/negative_controls.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks.

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The files under `src/ports/wg/` are adapted from GotaTun and stay under its licenses:
MPL-2.0 ([`LICENSE`](src/ports/wg/LICENSE)) for what was contributed after 2026-03-05, and BSD-3-Clause
([`LICENSE-CLOUDFLARE`](src/ports/wg/LICENSE-CLOUDFLARE)) for what came from boringtun.
