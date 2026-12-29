#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum --check SOURCE-SHA256SUMS.txt
compiler=$(lean -g)
mathlib=$(git -C .lake/packages/mathlib rev-parse HEAD)
grep -Fx "lean commit $compiler" PIN.txt
grep -Fx "mathlib commit $mathlib" PIN.txt

# Only this build and pinned dependency libraries may supply objects.
# Compiling in this shell makes failures fatal even in the middle of the list.
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" ]]; then LEAN_PATH+=":$lib"; fi
done
while IFS= read -r src || [[ -n "$src" ]]; do
  obj="$out/${src%.lean}.olean"
  mkdir -p -- "${obj%/*}"
  echo "Checking $src"
  lean -j1 -M6000 -o "$obj" "$src" </dev/null 2>&1 | tee "$out/log"
  if [[ ! -s "$obj" ]] || grep -Eq "declaration uses 'sorry'|sorryAx" "$out/log"; then
    echo "No complete proof object for $src" >&2
    exit 1
  fi
done < BUILD-ORDER.txt
