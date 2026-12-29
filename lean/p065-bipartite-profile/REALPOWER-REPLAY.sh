#!/usr/bin/env bash
# Overlay onto the already verified P065 nine-module and eleven-module sources.
# Build the pinned base first if its proof objects are absent.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set pinned Lean 4.35.0 executable}"
: "${MATHLIB_PROJECT:?set same-pin Mathlib Lake project}"
"${LEAN_BIN}" --version | grep -F 'version 4.35.0'
test "$(git -C "${MATHLIB_PROJECT}/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
sha256sum -c REALPOWER-BASE-SOURCES.sha256
sha256sum -c REALPOWER-SHA256SUMS
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD"
for pkg in "${MATHLIB_PROJECT}/.lake/packages/"*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"; fi
done
while IFS= read -r module; do
  "${LEAN_BIN}" -j1 -M4096 -o "$module.olean" "$module.lean"
done < REALPOWER-ORDER
