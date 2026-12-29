#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j1 -M6000 -o "${f%.lean}.olean" "$f"; done < BUILD-ORDER.txt'
