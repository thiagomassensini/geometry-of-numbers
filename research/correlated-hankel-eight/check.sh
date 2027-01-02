#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
csa="$(cd "${1:?CSA checkout}" && pwd)"
gon="$(cd "${2:?compiled GoN checkout}" && pwd)"
carrier="$(cd "${3:?compiled CSA carrier}" && pwd)"
base="$(cd "${4:?validated #345 output}" && pwd)"
seven="$(cd "${5:?validated #346 output}" && pwd)"
test -s "$seven/RidgeOccupationSeven.olean"
out="$(mktemp -d "${TMPDIR:-/tmp}/ridge-eight.XXXXXXXX")"
echo "Audit output: $out"
paths=("$out" "$seven" "$base" "$carrier" "$gon/.lake/build/lib/lean")
for dep in material-integral-certificate material-pivot-certificate prime-camera-schur \
 corrected-green-source-ports sixth-odd-twelve-sources sixth-even-source-schur \
 critical-source-return theta-fifth-odd-pattern seventh-even-centered-source \
 seventh-odd-canonical-source return-block-compatibility; do
 paths+=("$gon/.lake/build/research/$dep")
done
cd "$csa"
export LEAN_PATH="$(IFS=:; echo "${paths[*]}"):$(lake env printenv LEAN_PATH)"
for m in EightTheta EightSource EightReference EightEvaluation CorrelatedReadout EightTrial EightCertificate RidgeOccupationEight EightAudit; do
 echo "Checking $m"
 lean -DwarningAsError=true --root="$here" -o "$out/$m.olean" "$here/$m.lean" 2>&1 | tee "$out/$m.log"
done
python3 scripts/check_lean_axiom_output.py "$out/EightAudit.log"
