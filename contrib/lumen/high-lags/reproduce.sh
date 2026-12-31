#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
sources=("$here/../first-derivative" "$here/../second-derivative")
sources+=("$here/../fejer" "$here/../near-vertex")
sources+=("$here")
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(for src in "${sources[@]}"; do
    awk '/^import Mathlib\./ {print $2}' "$src"/*.lean
  done | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_modules() {
  local name
  cd "${sources[$1]}"
  shift
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
check_modules 0 KLStrip KLCoefficient KLTelescope KLDiscrete KLMean KLGrid
check_modules 1 SDSpacing SDBands SDDiscrete SDMean SDVariation SDTest SDGrid
check_modules 2 FJWave FJLower FJExpansion FJCount FJSums
check_modules 3 NVGrid NVGeometry NVWindow
check_modules 4 HLShape HLStrip HLCurve HLWindow HLSingle HLTotal HLResponse
cat > "$out/Audit.lean" <<'LEAN'
import HLResponse
#print Lumen.NearVertex.window
#print Lumen.NearVertex.sample
#print Lumen.KL.wave
#print Lumen.KL.speed
#print Lumen.Fejer.moment
#print Lumen.Fejer.block
#check Lumen.KL.first_derivative
#check Lumen.Second.small_span
#check Lumen.Fejer.total
#check Lumen.Fejer.reciprocal_sum
LEAN
awk '$1=="def" || $1=="abbrev" {print "#print Lumen.HighLag."$2}
     $1=="theorem" {print "#check Lumen.HighLag."$2; print "#print axioms Lumen.HighLag."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
