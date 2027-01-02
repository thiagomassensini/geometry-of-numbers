#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "${1:?CSA checkout with Mathlib}"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for f in "$here/../green-orientation/Orientation.lean" "$here/Polar.lean"; do
  m=$(basename "$f" .lean)
  lean --root="$(dirname "$f")" -DwarningAsError=true -o "$tmp/$m.olean" "$f" | tee "$tmp/$m.log"
  python3 scripts/check_lean_axiom_output.py "$tmp/$m.log"
done
cd "$tmp"
python3 -B "$here/probe.py"
cmp summary.csv "$here/summary.csv"
cmp terms.csv "$here/terms.csv"
echo "Reproduced both C3 tables."
