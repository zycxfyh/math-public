#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
project="$(dirname "$here")"
if [[ $# == 0 ]]; then
  cd "$project"
  exec lake env bash "$here/replay.sh" --inside-lake
fi
[[ $# == 1 && "$1" == --inside-lake ]]
cd "$here"
sha256sum -c SHA256SUMS
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = b7808c32e98265187e4a9da8ff7380cebbf94efc
lean --version | grep -F '4.38.0-rc2'
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
while IFS= read -r f || [[ -n "$f" ]]; do
  f="${f%$'\r'}"
  [[ "$f" =~ ^[A-Za-z0-9_]+\.lean$ ]]
  case "$f" in
    UlamCore.lean|UlamCheck.lean) cp -- "$here/../$f" "$work/$f" ;;
    *) cp -- "$here/$f" "$work/$f" ;;
  esac
done < "$here/BUILD_ORDER.txt"
cd "$work"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
while IFS= read -r f || [[ -n "$f" ]]; do
  f="${f%$'\r'}"
  lean -j1 -o "${f%.lean}.olean" "$f"
done < "$here/BUILD_ORDER.txt"
