#!/bin/sh
set -eu
cd "$(dirname "$0")"
test -n "${LEAN_PATH-}"
sha256sum -c MIDDLEPOWER-SHA256SUMS
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while IFS= read -r source; do
  if test "$source" = IndependentMiddlePowerFullAudit.lean; then
    "${LEAN:-lean}" -j1 -M4096 "$source"
  else
    "${LEAN:-lean}" -j1 -M4096 -o "${source%.lean}.olean" "$source"
  fi
done < MIDDLEPOWER-ORDER.txt
