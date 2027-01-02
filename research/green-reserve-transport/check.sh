#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "${1:?CSA checkout with Mathlib}"
lake env lean -DwarningAsError=true "$here/Transport.lean" | tee "$tmp/log"
python3 scripts/check_lean_axiom_output.py "$tmp/log"
cd "$tmp"
python3 -B "$here/transport.py" > result.txt
cmp result.txt "$here/result.txt"
cmp transport.csv "$here/transport.csv"
echo "Reserve transport reproduced."
