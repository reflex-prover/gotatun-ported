#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../third_party"
url=$(sed -n 's/^url=//p' wg.lock)
commit=$(sed -n 's/^commit=//p' wg.lock)
if [[ ! -d wg/.git ]]; then
    git init -q wg
fi
if [[ $(git -C wg rev-parse -q --verify HEAD || true) != "$commit" ]]; then
    git -C wg fetch -q --depth 1 "$url" "$commit"
    git -C wg checkout -q --detach FETCH_HEAD
fi
[[ $(git -C wg rev-parse HEAD) == "$commit" ]] || { echo "Wrong upstream commit" >&2; exit 1; }
git -C wg diff --quiet HEAD -- || { echo "Modified upstream tree" >&2; exit 1; }
echo "gotatun @ $commit"
