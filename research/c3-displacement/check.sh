#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?CSA checkout}"
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
lake env lean -DwarningAsError=true "$src/Displacement.lean" | tee "$tmp"
python3 scripts/check_lean_axiom_output.py "$tmp"
