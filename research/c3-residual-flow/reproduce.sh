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
mkdir holdout
python3 -B "$src/flow.py" "$input"
(cd holdout && python3 -B "$src/flow.py" "$input" 32)
for f in steps.csv channels.csv holdout/steps.csv holdout/channels.csv; do
  cmp "$src/$f" "$f"
done
echo "Four CSVs reproduced."
python3 "$src/stats.py"
