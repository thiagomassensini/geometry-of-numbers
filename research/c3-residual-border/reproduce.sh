#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
input="$(realpath "${1:?historical moments file}")"
cd "$tmp"
PYTHONDONTWRITEBYTECODE=1 python3 "$src/border.py" "$input" 32
for f in border.csv iterations.csv; do cmp "$src/$f" "$tmp/$f"; done
echo 'Two CSVs reproduced.'
RESIDUAL_STATE=1 PYTHONDONTWRITEBYTECODE=1 python3 "$src/border.py" "$input" 32
for f in state-border.csv state-iterations.csv; do cmp "$src/$f" "$tmp/$f"; done
echo "State CSVs reproduced."
