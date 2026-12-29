#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c THREEPOWER-SHA256SUMS
python3 - <<'PIN'
import json
from pathlib import Path

packages = json.loads(Path("lake-manifest.json").read_bytes())["packages"]
revs = [p.get("rev") for p in packages if p.get("name") == "mathlib"]
if revs != ["56a005855ea17e0b0958f73ec801ae140b0a1679"]:
    raise SystemExit("Mathlib pin mismatch")
PIN
lake env bash -euo pipefail <<'BUILD'
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  while IFS= read -r f || [[ -n "$f" ]]; do
    lean -j1 -M6000 -o "${f%.lean}.olean" "$f"
  done < THREEPOWER-ORDER.txt
BUILD
