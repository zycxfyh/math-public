#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake --version | grep -F 'Lean version 4.35.0'
lake env bash -c 'set -euo pipefail
export LEAN_PATH="$PWD/proof:$LEAN_PATH"
cd proof
while IFS= read -r module; do
  [ -z "$module" ] && continue
  f=$(printf "%s" "$module" | tr . /)
  lean -j1 -M6000 -o "$f.olean" "$f.lean"
done < ../BUILD_ORDER.txt'
