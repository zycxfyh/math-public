#!/bin/sh
# Use the already installed exact Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
# LEAN_PATH must contain the genuine previously qualified dependency objects and pinned Mathlib.
set -eu
cd "$(dirname "$0")"
test -n "${LEAN_PATH-}"
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while IFS= read -r module; do
  if test "$module" = CubicFreshAudit; then
    "${LEAN:-lean}" -j1 -M4096 "$module.lean"
  else
    "${LEAN:-lean}" -j1 -M4096 -o "$module.olean" "$module.lean"
  fi
done < CUBIC-ORDER.txt
