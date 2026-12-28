#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
LEAN_BIN=${LEAN_BIN:-lean}
"$LEAN_BIN" --version | grep -F 'version 4.35.0'
export LEAN_PATH="$PWD"
for f in Height3Core Height3Schedule Height3Exchange Height3PosetDraft Height3MapLiftDraft Height3MobiusDraft Height3BottomDraft Height3IncidenceDraft Height3CanonicalDraft Height3StateDraft Height3WinningDraft Height3OriginalInterface Height3Controls Height3Intersection Height3RawFamily Height3RawSubfamilies; do
  "$LEAN_BIN" -j1 -M1024 -o "$f.olean" "$f.lean"
done
"$LEAN_BIN" -j1 -M1024 NCIHeight3IndependentAudit.lean
