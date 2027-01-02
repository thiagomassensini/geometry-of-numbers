#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
csa="$(cd "${1:?CSA checkout}" && pwd)"
gon="$(cd "${2:?compiled GoN}" && pwd)"
carrier="$(cd "${3:?CSA carrier}" && pwd)"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
paths=("$out" "${4:?nine}" "${5:?eight}" "${6:?seven}" "${7:?six}" "$carrier" "$gon/.lake/build/lib/lean")
for dep in material-integral-certificate material-pivot-certificate prime-camera-schur \
 corrected-green-source-ports sixth-odd-twelve-sources sixth-even-source-schur \
 critical-source-return theta-fifth-odd-pattern seventh-even-centered-source \
 seventh-odd-canonical-source return-block-compatibility; do
 paths+=("$gon/.lake/build/research/$dep")
done
cd "$csa"
export LEAN_PATH="$(IFS=:; echo "${paths[*]}"):$(lake env printenv LEAN_PATH)"
for f in "$here/../anisotropic-reserve/Memory.lean" "$here/Tail.lean" "$here/NinthTail.lean"; do
  m="$(basename "$f" .lean)"
  lean --root="$(dirname "$f")" -DwarningAsError=true -o "$out/$m.olean" "$f" | tee "$out/$m.log"
  python3 scripts/check_lean_axiom_output.py "$out/$m.log"
done
