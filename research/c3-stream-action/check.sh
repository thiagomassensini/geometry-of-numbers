#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "${1:?CSA checkout}"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for f in "$src/../c3-frozen-reference/Frozen.lean" "$src/../c3-residual-flow/Residual.lean" "$src/../c3-residual-border/Border.lean" "$src/Stream.lean"; do
  m="$(basename "$f" .lean)"
  lean --root="$(dirname "$f")" -DwarningAsError=true -o "$tmp/$m.olean" "$f" | tee "$tmp/$m.log"
  python3 scripts/check_lean_axiom_output.py "$tmp/$m.log"
done
