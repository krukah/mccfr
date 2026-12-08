#!/usr/bin/env bash
# Copy the atlas into a site as a standalone page: <site>/assets/mccfr/{atlas.html,data.json}.
# Run atlas/build.sh first for a fresh data.json. Usage: atlas/publish.sh ~/Code/krukah.github.io
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
site="${1:?usage: atlas/publish.sh <site>}"
test -f "$here/data.json" || { echo "atlas/data.json is missing: run atlas/build.sh first" >&2; exit 1; }
out="$site/assets/mccfr"
mkdir -p "$out"
# index.html is a page body for the artifact host, which adds the document shell; a plain host needs it here.
{
  printf '<!doctype html>\n<html lang="en">\n<meta charset="utf-8">\n'
  printf '<meta name="viewport" content="width=device-width, initial-scale=1">\n'
  cat "$here/index.html"
} > "$out/atlas.html"
cp "$here/data.json" "$out/data.json"
echo "wrote $out/atlas.html and $out/data.json"
