#!/bin/sh
set -eu
cd "$(dirname "$0")"
test -n "${LEAN_PATH-}"
sha256sum -c FIVE-HALVES-SHARP-PRIOR-SOURCES.sha256
sha256sum -c FIVE-HALVES-SHARP-SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while IFS= read -r source; do
  "${LEAN:-lean}" -j1 -M4096 -o "${source%.lean}.olean" "$source"
done < FIVE-HALVES-SHARP-ORDER.txt
