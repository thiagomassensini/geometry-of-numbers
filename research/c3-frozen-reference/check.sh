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
PYTHONDONTWRITEBYTECODE=1 python3 "$src/probe.py" "$input" "$tmp"
for f in summary.csv pairs.csv steps.csv terminal-intervals.csv; do
  cmp "$src/$f" "$tmp/$f"
done
echo 'Four CSVs reproduced.'
