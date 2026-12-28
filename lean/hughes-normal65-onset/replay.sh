#!/usr/bin/env bash
set -euo pipefail
packet=$(cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(cd -- "${1:?Pass a disposable pinned RunGameZ checkout}" && pwd -P)
expected=6a5ced7edf8e6040d5bdf36c3a82533d00639279
mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(git -C "$checkout" rev-parse HEAD)" = "$expected"
git -C "$checkout" diff --quiet HEAD --
test "$(git -C "$checkout/.lake/packages/mathlib" rev-parse HEAD)" = "$mathlib"
(cd "$packet" && sha256sum -c SHA256SUMS)
cd "$checkout"
lake --version | grep -F 'Lean version 4.35.0'
while IFS= read -r -d '' f; do
  rel=${f#"$packet/"}
  test "$rel" != "$f"
  if [[ -e "$rel" ]]; then
    cmp "$f" "$rel" || { echo "Conflicting source: $rel"; exit 1; }
  else
    mkdir -p -- "$(dirname -- "$rel")"
    cp -- "$f" "$rel"
  fi
done < <(find "$packet/RunGameZ" -type f -name '*.lean' -print0)
build() {
  local targets
  while (( $# )); do
    targets=("+$1:olean"); shift
    if (( $# )); then targets+=("+$1:olean"); shift; fi
    LEAN_NUM_THREADS=${#targets[@]} lake --fail-fast build "${targets[@]}"
  done
}
modules() {
  local f base
  mods=()
  for f in "$@"; do
    [[ -f "$f" ]] || { echo "Missing proof shard: $f"; return 1; }
    base=${f%.lean}; mods+=("${base//\//.}")
  done
}
build RunGameZ.FiniteTable3Val
build RunGameZ.Normal65SmallAdapter
for family in SharpOnset Normal65SmallP Normal65SmallNW; do
  modules RunGameZ/"$family"/Table????.lean
  test "${#mods[@]}" -eq 16
  build "${mods[@]}"
  build "RunGameZ.$family.Table"
  modules RunGameZ/"$family"/Check???????.lean
  test "${#mods[@]}" -eq 128
  build "${mods[@]}"
  case "$family" in
    SharpOnset) build RunGameZ.SharpOnset.Opening ;;
    Normal65SmallP) build RunGameZ.Normal65SmallPResult ;;
    Normal65SmallNW) build RunGameZ.Normal65SmallNWResult ;;
  esac
done
build RunGameZ.SharpOnsetFinal
LEAN_NUM_THREADS=1 lake env lean "$packet/IndependentAudit.lean"
