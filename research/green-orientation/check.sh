#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "${1:?CSA checkout with Mathlib}"
lake env lean -DwarningAsError=true "$here/Orientation.lean" | tee "$tmp/audit"
python3 scripts/check_lean_axiom_output.py "$tmp/audit"
cd "$tmp"
python3 -B "$here/probe.py" | tee result.log
cmp margins.csv "$here/margins.csv"
cmp result.log "$here/result.log"
echo "C3 tables and stress test reproduced."
