#!/usr/bin/env bash
# Overlay on existing four verified P065 source groups (9+11+7+8).
# The prior proof objects must be available or built from their exact sources.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set pinned Lean 4.35.0 executable}"
: "${MATHLIB_PROJECT:?set same-pin Mathlib Lake project}"
"${LEAN_BIN}" --version | grep -F 'version 4.35.0'
test "$(git -C "${MATHLIB_PROJECT}/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
sha256sum -c SHA256SUMS
sha256sum -c ANALYTIC-SHA256SUMS
sha256sum -c REALPOWER-SHA256SUMS
sha256sum -c SATURATION-SHA256SUMS
sha256sum -c K3SIX-SHA256SUMS
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD"
for pkg in "${MATHLIB_PROJECT}/.lake/packages/"*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"; fi
done
while IFS= read -r module; do
  "${LEAN_BIN}" -j1 -M4096 -o "$module.olean" "$module.lean"
done < K3SIX-ORDER.txt
"${LEAN_BIN}" -j1 -M4096 K3SixFreshAxiomAudit.lean
