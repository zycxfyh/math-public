#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="$(cd ../nci-height3 && pwd -P)"
sha256sum -c SHA256SUMS
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake --version | grep -F 'Lean version 4.35.0'
(cd "$base" && bash replay.sh)
export BASE="$base"
lake env bash -c 'set -euo pipefail
export LEAN_PATH="$PWD:$BASE:$LEAN_PATH"
while IFS= read -r f; do
  [ -z "$f" ] && continue
  lean -j1 -M4096 -o "$f.olean" "$f.lean"
done < BUILD_ORDER.txt'
