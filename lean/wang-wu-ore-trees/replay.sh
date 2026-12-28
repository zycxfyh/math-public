#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean --version | grep -F 'version 4.37.0-rc1'
# Keep the exact Lake manifest and populate its pinned dependencies/cache beforehand.
lake build
lake env lean MathResearch.lean
sha256sum -c SHA256SUMS
# Optional independent check regenerates the proof closure locally.
if [[ "${1:-}" = "--independent" ]]; then
  python -B audit.py
fi
