#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?CSA checkout with Mathlib}"
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true "$here/Transport.lean" | tee "$log"
test "$(grep -c 'depends on axioms' "$log")" -eq 10
python3 scripts/check_lean_axiom_output.py "$log"
python3 "$here/bounds.py"
