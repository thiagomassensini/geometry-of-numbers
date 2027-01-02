#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 "$src/rebuild.py" moments.txt
echo '1f9ce638af931148acc9b948c0cec2317bb109a3281d1f73f71c3d515eb5450d  moments.txt' | sha256sum -c -
for d in 0 35 50; do
  for s in 0 1; do
    python3 "$src/map.py" moments.txt "$s" "$d"
  done
done
for file in "$src"/*.csv; do cmp "$file" "$(basename "$file")"; done
echo 'All CSVs reproduced.'
