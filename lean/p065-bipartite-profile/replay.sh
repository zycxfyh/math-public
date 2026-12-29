#!/usr/bin/env bash
# Set LEAN_BIN to the pinned distribution's lean executable, and
# MATHLIB_PROJECT to the already pinned Lake project containing .lake/packages.
# The official Mathlib cache for the imported modules must be available.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set absolute path of Lean 4.35.0 executable}"
: "${MATHLIB_PROJECT:?set absolute path of exact Lake project}"
"${LEAN_BIN}" --version | grep -F 'version 4.35.0'
test "$(git -C "${MATHLIB_PROJECT}/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD"
for pkg in "${MATHLIB_PROJECT}/.lake/packages/"*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
  fi
done
sha256sum -c SHA256SUMS
while IFS= read -r module; do
  "${LEAN_BIN}" -j1 -M4096 -o "$module.olean" "$module.lean"
done < ORDER
