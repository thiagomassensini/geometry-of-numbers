#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "${1:?CSA checkout with Mathlib}"
lake env lean -DwarningAsError=true "$here/Connected.lean" | tee "$tmp/log"
python3 scripts/check_lean_axiom_output.py "$tmp/log"
cd "$tmp"
python3 -B "$here/probe.py" > mixture.txt
cmp mixture.txt "$here/mixture.txt"
cmp reserves.csv "$here/reserves.csv"
echo "Exact mixture and C3 reproduced."
