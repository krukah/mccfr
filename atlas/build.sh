#!/usr/bin/env bash
# Regenerate atlas/data.json from the built library. View with: python3 -m http.server -d atlas
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
lake build Mccfr
raw="$(mktemp)"
trap 'rm -f "$raw"' EXIT
lake env lean atlas/Extract.lean | grep "^\[" > "$raw"  # linters may print warnings around the JSON
python3 atlas/build.py "$root" "$raw" atlas/data.json
