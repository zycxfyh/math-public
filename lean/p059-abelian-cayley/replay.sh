#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = b7808c32e98265187e4a9da8ff7380cebbf94efc
test "$(lake env lean -g)" = f0762daa887268d43a6198ba4c4eed7f8e3ad59b
lake env bash -c '
set -euo pipefail
root="$PWD"
pkg="$root/.lake/packages/mathlib"
# Only these two exact Mathlib modules may need cache objects; do not shadow or overwrite the package.
while IFS= read -r m; do
  [ -z "$m" ] && continue
  case "$m" in
    Mathlib/*)
      cmp "$root/native-mathlib-cache-source/$m.lean" "$pkg/$m.lean"
      o="$pkg/.lake/build/lib/lean/$m.olean"
      if [ ! -f "$o" ]; then
        mkdir -p "$(dirname "$o")"
        (cd "$pkg"; lean -j1 -M1120 -o "$o" "$m.lean")
      fi
      ;;
  esac
done < "$root/UPSTREAM-BUILD-ORDER.txt"
export LEAN_PATH="$root:$LEAN_PATH"
while IFS= read -r m; do
  [ -z "$m" ] && continue
  case "$m" in
    Mathlib/*) ;;
    Cslib/*|CslibFrontier/*) lean -j1 -M1120 -o "$m.olean" "$m.lean" ;;
    *) exit 1 ;;
  esac
done < "$root/UPSTREAM-BUILD-ORDER.txt"
while IFS= read -r f; do
  [ -z "$f" ] && continue
  lean -j1 -M1120 -o "${f%.lean}.olean" "$f"
done < "$root/BUILD_ORDER.txt"'
