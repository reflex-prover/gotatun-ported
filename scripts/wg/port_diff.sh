#!/usr/bin/env bash
# Check raw hunks, including declarations, then compare normalized functions.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_wg.sh
python3 -I scripts/wg/port_diff.py third_party/wg/gotatun-noise/src
