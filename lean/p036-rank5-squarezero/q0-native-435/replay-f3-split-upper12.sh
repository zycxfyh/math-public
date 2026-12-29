#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?set exact pinned Lean 4.35.0 executable}"
: "${LEAN_PATH:?set exact pinned Mathlib and dependencies library paths}"
"$LEAN_BIN" --version | grep -F 'version 4.35.0'
sha256sum -c SOURCE-SHA256SUMS.txt
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD:$LEAN_PATH"
while IFS= read -r source; do
 "$LEAN_BIN" -j1 -M3072 -o "${source%.lean}.olean" "$source"
done < F3SPLITUPPER12-BUILD-ORDER.txt
