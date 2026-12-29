#!/bin/sh
# Pinned Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
# Provide previously qualified original dependency objects via LEAN_PATH.
set -eu
cd "$(dirname "$0")"
test -n "${LEAN_PATH-}"
sha256sum -c GENERALK-SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while IFS= read -r module; do
  case "$module" in
    IndependentGeneralKFoundationAudit|IndependentGeneralKFinalAudit)
      "${LEAN:-lean}" -j1 -M4096 "$module.lean";;
    *) "${LEAN:-lean}" -j1 -M4096 -o "$module.olean" "$module.lean";;
  esac
done < GENERALK-ORDER.txt
