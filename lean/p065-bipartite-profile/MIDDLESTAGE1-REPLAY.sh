#!/bin/sh
set -eu
cd "$(dirname "$0")"
test -n "${LEAN_PATH-}"
sha256sum -c MIDDLESTAGE1-SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while IFS= read -r source; do
  "${LEAN:-lean}" -j1 -M4096 -o "${source%.lean}.olean" "$source"
done < MIDDLESTAGE1-ORDER.txt
