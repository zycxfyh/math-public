#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
sha256sum -c FIELD-SHA256SUMS
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake --version | grep -F 'Lean version 4.35.0'
lake env bash -c 'set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
while IFS= read -r f; do
  [ -z "$f" ] && continue
  lean -j1 -M4500 -o "$(printf "%s" "$f" | sed "s/[.]lean$/.olean/")" "$f"
done < BUILD_ORDER.txt'
