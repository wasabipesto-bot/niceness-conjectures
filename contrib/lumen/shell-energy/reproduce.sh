#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
sources=("$here/../first-derivative" "$here/../second-derivative")
sources+=("$here/../fejer" "$here/../vertex-shell" "$here/../near-vertex" "$here/../far-intervals" "$here")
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
check_modules 2 FJWave FJLower FJExpansion FJCount FJSums FJQuadratic FJVertex
check_modules 3 VSGeometry VSCover VSSmall VSScale VSFourier VSCount
check_modules 4 NVGrid NVGeometry NVOff NVCentral NVOuter NVCubic NVWindow NVNear
check_modules 5 FIPartition FICurvature FISplit FIRanks FIMode
check_modules 6 SEShell SECombine SEFactors SEBound
cat > "$out/Audit.lean" <<'LEAN'
import SEBound
#print Lumen.Intervals.Scales
#print Lumen.Intervals.harmonic
#print Lumen.Intervals.reciprocal
#print Lumen.NearVertex.sample
#print Lumen.NearVertex.term
#print Lumen.Intervals.weight
#print Lumen.Intervals.start
#print Lumen.Intervals.energy
#print Lumen.NearVertex.average
#print Lumen.NearVertex.window
#print Lumen.KL.phase
#print Lumen.KL.wave
#print Lumen.Shell.Resonant
#print Lumen.Fejer.Near
#print Lumen.Fejer.vertex
#print Lumen.Intervals.Vertex
#print Lumen.NearVertex.Resonance
#print Lumen.NearVertex.argument
#check Lumen.Shell.shell_bound
#check Lumen.Intervals.mode_off
#check Lumen.Intervals.mode_cubic
LEAN
awk '$1=="def" || $1=="structure" {print "#print Lumen.ShellEnergy."$2}
     $1=="theorem" {print "#check Lumen.ShellEnergy."$2; print "#print axioms Lumen.ShellEnergy."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
