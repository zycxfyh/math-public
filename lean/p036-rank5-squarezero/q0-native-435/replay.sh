#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set exact pinned Lean 4.35.0 executable}"
: "${LEAN_PATH:?set exact pinned Mathlib and dependencies library paths}"
"$LEAN_BIN" --version | grep -F 'version 4.35.0'
sha256sum -c SOURCE-SHA256SUMS.txt
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Q0NativeUpper Q0NativeWitness Q0NativeWitnessRecurrence IndependentAudit; do
 "$LEAN_BIN" -j1 -M2048 -o "$mod.olean" "$mod.lean"
done
# Intentional negative controls are separate from accepted source.
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
for mod in NegativePrincipal NegativePlenary; do
 cp "expected-failure/$mod.lean.txt" "$t/$mod.lean"
 if "$LEAN_BIN" -j1 -M2048 -o "$t/$mod.olean" "$t/$mod.lean" >"$t/$mod.log" 2>&1; then
  echo "unexpected acceptance of $mod" >&2; exit 1
 fi
 grep -F 'unsolved goals' "$t/$mod.log"
 grep -F 'False' "$t/$mod.log"
 test ! -e "$t/$mod.olean"
done
