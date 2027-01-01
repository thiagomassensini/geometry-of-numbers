#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
csa="${1:?provide a CSA checkout with C2CutoffOccupation built}"
csa="$(cd "$csa" && pwd)"
gon="${2:-$root}"
gon="$(cd "$gon" && pwd)"
carrier="${3:-$csa/.lake/build/lib/lean}"
carrier="$(cd "$carrier" && pwd)"
out="$(mktemp -d "${TMPDIR:-/tmp}/ridge-six.XXXXXXXX")"
echo "Audit output: $out"
paths=("$out" "$carrier" "$gon/.lake/build/lib/lean")
for dep in material-integral-certificate material-pivot-certificate prime-camera-schur \
    corrected-green-source-ports sixth-odd-twelve-sources sixth-even-source-schur \
    critical-source-return theta-fifth-odd-pattern seventh-even-centered-source return-block-compatibility; do
  paths+=("$gon/.lake/build/research/$dep")
done
cd "$csa"
export LEAN_PATH="$(IFS=:; echo "${paths[*]}"):$(lake env printenv LEAN_PATH)"
compile() {
  local dir="$1" name="$2"
  echo "Checking $name"
  lean -DwarningAsError=true --root="$dir" -o "$out/$name.olean" "$dir/$name.lean" 2>&1 | tee "$out/$name.log"
}
# The CSA #132 checkout does not include #118. Rebuild that single
# dependency from its exact Git object without writing to either cache.
ns=CarrySelfAdjointOperator
module=CompletedNativeC2CentralLegEnergyLimit
rev=9f3e0438182379f8a3fc12b369154f1c1335f9a2
test -s "$carrier/$ns/C2CutoffOccupation.olean"
mkdir "$out/$ns"
for path in "$carrier/$ns"/*; do
  [[ "${path##*/}" == "$module".* ]] || ln -s "$path" "$out/$ns/"
done
git show "$rev:$ns/$module.lean" > "$out/$ns/$module.lean"
lean -DwarningAsError=true --root="$out" -o "$out/$ns/$module.olean" "$out/$ns/$module.lean"
compile "$root/research/structural-native-krylov-gap" CanonicalClockGap
compile "$root/research/structural-native-krylov-gap" Regression
compile "$root/research/canonical-native-boundary-transfer" CanonicalBoundaryTransfer
compile "$here" RidgeOccupationSix
compile "$here" RidgeOccupationAudit
python3 scripts/check_lean_axiom_output.py "$out/RidgeOccupationAudit.log"
