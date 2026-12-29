#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS.txt
sha256sum -c MIXED-SHA256SUMS
python3 derive646.py
lake env bash -euo pipefail <<'BUILD'
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  while IFS= read -r f || [[ -n "$f" ]]; do
    lean -j1 -M6000 -o "${f%.lean}.olean" "$f"
  done < MIXED-ORDER.txt
BUILD
