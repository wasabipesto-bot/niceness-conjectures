#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
first="$here/../first-derivative"
second="$here/../second-derivative"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
nv="$here/../near-vertex"
if [[ ! -f "$nv/NVNear.lean" ]]; then
  git -C "$here/../../.." archive b67c1b111c41cdd9b8597125e16705cae066ed6f -- contrib/lumen/near-vertex | tar -x -C "$out"
  nv="$out/contrib/lumen/near-vertex"
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$nv"/*.lean "$first"/*.lean "$second"/*.lean | sort -u)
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
check_modules SDSpacing SDBands SDDiscrete SDMean SDVariation SDTest SDGrid
cd "$nv"
check_modules NVGrid NVGeometry NVOff NVCentral NVOuter NVCubic NVWindow NVNear
cd "$here"
check_modules FIPartition FICurvature FISplit FIRanks FIMode
cat > "$out/Audit.lean" <<'LEAN'
import FIMode
open Lumen.KL
#print phase
#print speed
#print bend
#print wave
#print spanGrid
#print Lumen.NearVertex.window
#print Lumen.NearVertex.term
#print Lumen.NearVertex.sample
#print Lumen.NearVertex.average
#print Lumen.NearVertex.center
#print Lumen.Intervals.Scales
#check Lumen.Second.grid_sum
LEAN
awk '$1=="def" {print "#print Lumen.Intervals."$2}
     $1=="theorem" {print "#check Lumen.Intervals."$2; print "#print axioms Lumen.Intervals."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
