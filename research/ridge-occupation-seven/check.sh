#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
csa="$(cd "${1:?CSA checkout with C2CutoffOccupation built}" && pwd)"
gon="$(cd "${2:-$root}" && pwd)"
carrier="$(cd "${3:-$csa/.lake/build/lib/lean}" && pwd)"
base="${4:-}"
if [[ -z "$base" ]]; then
  log="$(mktemp)"
  bash "$root/research/ridge-occupation-six/check.sh" "$csa" "$gon" "$carrier" | tee "$log"
  base="$(sed -n 's/^Audit output: //p' "$log" | head -1)"
fi
test -s "$base/RidgeOccupationSix.olean"
out="$(mktemp -d "${TMPDIR:-/tmp}/ridge-seven.XXXXXXXX")"
echo "Audit output: $out"
paths=("$out" "$base" "$carrier" "$gon/.lake/build/lib/lean")
for dep in material-integral-certificate material-pivot-certificate prime-camera-schur \
    corrected-green-source-ports sixth-odd-twelve-sources sixth-even-source-schur \
    critical-source-return theta-fifth-odd-pattern seventh-even-centered-source \
    seventh-odd-canonical-source return-block-compatibility; do
  paths+=("$gon/.lake/build/research/$dep")
done
cd "$csa"
export LEAN_PATH="$(IFS=:; echo "${paths[*]}"):$(lake env printenv LEAN_PATH)"
for m in OddSevenSource OddSevenReference OddSevenEvaluation OddSevenBoxes OddSevenTrial OddSevenCertificate RidgeOccupationSeven OddSevenAudit; do
  echo "Checking $m"
  lean -DwarningAsError=true --root="$here" -o "$out/$m.olean" "$here/$m.lean" 2>&1 | tee "$out/$m.log"
done
python3 scripts/check_lean_axiom_output.py "$out/OddSevenAudit.log"
