#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set exact pinned Lean 4.35.0 executable}"
: "${LEAN_PATH:?set exact pinned Mathlib and dependency library paths}"
bash replay.sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
while IFS= read -r mod; do
 "$LEAN_BIN" -j1 -M3072 -o "$mod.olean" "$mod.lean"
done < P10-BUILD-ORDER.txt
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
for mod in P10NativeGuardRedWord P10NativeGuardRedSeed; do
 cp "expected-failure/$mod.lean.txt" "$t/$mod.lean"
 if "$LEAN_BIN" -j1 -M3072 -o "$t/$mod.olean" "$t/$mod.lean" >"$t/$mod.log" 2>&1; then
  echo "unexpected acceptance of $mod" >&2; exit 1
 fi
 grep -F 'unsolved goals' "$t/$mod.log"
 grep -F 'False' "$t/$mod.log"
 test ! -e "$t/$mod.olean"
done
