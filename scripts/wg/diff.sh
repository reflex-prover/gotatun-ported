#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_wg.sh
: "${VERUS_BIN:?Set VERUS_BIN to the Verus release binary}"
vdir=$(dirname "$(realpath "$VERUS_BIN")")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$REFLEX" && "$VERUS_BIN" --cfg vstd_hash_wf --crate-name=wg_port --crate-type=rlib --compile \
    "$CASE_REL/src/wg_harness.rs" -o "$out/libwg_port.rlib")
cargo +1.100.1 rustc --locked --manifest-path scripts/wg/Cargo.toml --bin diff -- \
    -L "dependency=$vdir" --extern "wg_port=$out/libwg_port.rlib" --extern "vstd=$vdir/libvstd.rlib"
"${CARGO_TARGET_DIR:-scripts/wg/target}/debug/diff"
