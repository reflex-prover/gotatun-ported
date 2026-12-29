#!/usr/bin/env bash
# Recovery-path witnesses on unmodified gotatun-noise, independent of the Verus port.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/scripts/wg/target}
scripts/fetch_wg.sh
cargo +1.100.1 run --locked --manifest-path scripts/wg/Cargo.toml --bin recovery
