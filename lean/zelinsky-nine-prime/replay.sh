#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake --version | grep -F 'Lean version 4.35.0'
lake env bash -c 'set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
for order in BUILD_ORDER.txt TAIL_ROOT_ORDER.txt; do
  while IFS= read -r raw; do
    f=$(printf "%s" "$raw" | tr -d "\r")
    [ -z "$f" ] && continue
    lean -j1 -o "$(printf "%s" "$f" | sed "s/[.]lean$/.olean/")" "$f"
  done < "$order"
done'
