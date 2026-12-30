#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
first="$here/../first-derivative"
second="$here/../second-derivative"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$first"/*.lean "$second"/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_modules() {
  local name
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
cd "$first"
check_modules KLStrip KLCoefficient KLTelescope KLDiscrete KLMean KLGrid
cd "$second"
check_modules SDSpacing SDBands SDDiscrete SDMean SDVariation SDTest
cd "$here"
check_modules FJWave FJLower FJExpansion FJCount FJSums FJQuadratic FJVertex
cat > "$out/Audit.lean" <<'LEAN'
import FJVertex
#print Lumen.KL.wave
#print Lumen.KL.point
#print Lumen.KL.between
#check Lumen.Second.second_derivative
#check Real.mul_abs_le_abs_sin
#check Real.abs_sin_le_abs
LEAN
awk '$1=="def" {print "#print Lumen.Fejer."$2}
     $1=="theorem" {print "#check Lumen.Fejer."$2; print "#print axioms Lumen.Fejer."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
