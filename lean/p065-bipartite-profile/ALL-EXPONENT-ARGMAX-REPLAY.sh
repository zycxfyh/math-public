#!/bin/sh
set -eu
cd "$(dirname "$0")"
test -n "${LEAN_PATH-}"
sha256sum -c ALL-EXPONENT-ARGMAX-PRIOR-SOURCES.sha256
sha256sum -c ALL-EXPONENT-ARGMAX-SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while IFS= read -r source; do
  "${LEAN:-lean}" -j1 -M4096 -o "${source%.lean}.olean" "$source"
done < ALL-EXPONENT-ARGMAX-ORDER.txt
