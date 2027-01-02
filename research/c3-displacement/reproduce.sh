#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
if [ "$#" -gt 0 ]; then
  input="$(realpath "$1")"
else
  input="$tmp/moments.txt"
  python3 "$src/../c3-age/rebuild.py" "$input"
fi
cd "$tmp"
python3 -B "$src/probe.py" "$input" 32
cmp displacement.csv "$src/displacement.csv"
python3 -B "$src/advance_probe.py" "$input" 32
python3 -B "$src/exact.py"
