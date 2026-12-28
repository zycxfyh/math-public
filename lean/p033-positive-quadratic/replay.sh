#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = b7808c32e98265187e4a9da8ff7380cebbf94efc
lake --version | grep -F '4.38.0-rc2'
lake env bash -c 'set -euo pipefail
export LEAN_PATH="$PWD:$LEAN_PATH"
while IFS= read -r f; do
  [ -z "$f" ] && continue
  lean -j1 -o "$(printf "%s" "$f" | sed "s/[.]lean$/.olean/")" "$f"
done < BUILD_ORDER.txt'
