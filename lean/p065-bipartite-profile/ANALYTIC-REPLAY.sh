#!/usr/bin/env bash
# Overlay these files alongside the prior nine P065 source modules.
# If no prior oleans exist, first replay the original exact base package.
# No source or old proof artifact is changed by this script except new outputs.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set pinned Lean 4.35.0 executable}"
: "${MATHLIB_PROJECT:?set exact Lake project}"
"${LEAN_BIN}" --version | grep -F 'version 4.35.0'
test "$(git -C "${MATHLIB_PROJECT}/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
sha256sum -c ANALYTIC-BASE-SOURCES.sha256
sha256sum -c ANALYTIC-SHA256SUMS
# For exact reuse of the recorded Linux objects, optionally run
# sha256sum -c ANALYTIC-BASE-OBJECTS.sha256. Fresh same-pin base proofs
# may have different serialization; the earlier native replay verifies them.
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD"
for pkg in "${MATHLIB_PROJECT}/.lake/packages/"*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
  fi
done
while IFS= read -r module; do
  "${LEAN_BIN}" -j1 -M4096 -o "$module.olean" "$module.lean"
done < ANALYTIC-ORDER
