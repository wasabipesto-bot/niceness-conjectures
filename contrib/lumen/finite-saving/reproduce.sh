#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
sources=("$here/../first-derivative" "$here/../second-derivative")
sources+=("$here/../fejer" "$here/../vertex-shell" "$here/../near-vertex" "$here/../far-intervals")
sources+=("$here/../shell-energy" "$here/../dyadic-energy" "$here")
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
check_modules 7 DEPartition DESum DEBound
check_modules 8 FSGrid FSRoots FSTerms FSFinite FSBase FSRecord
cat > "$out/Audit.lean" <<'LEAN'
import FSRecord
#print Lumen.DyadicEnergy.upper
#print Lumen.DyadicEnergy.depth
#print Lumen.DyadicEnergy.frequencies
#check Lumen.DyadicEnergy.twice_cutoff
#check Lumen.DyadicEnergy.mem_frequencies
#print Lumen.ShellEnergy.Grid
#print Lumen.ShellEnergy.height
#print Lumen.ShellEnergy.band
#print Lumen.ShellEnergy.mass
#print Lumen.ShellEnergy.rate
#print Lumen.Intervals.harmonic
#print Lumen.Intervals.reciprocal
#print Lumen.Intervals.weight
#print Lumen.Intervals.start
#print Lumen.NearVertex.average
#print Lumen.NearVertex.sample
#print Lumen.NearVertex.window
#print Lumen.NearVertex.term
#print Lumen.KL.phase
#print Lumen.KL.wave
#check Lumen.ShellEnergy.root_cube
#check Lumen.ShellEnergy.root_nonneg
#check Lumen.ShellEnergy.short_shell
LEAN
awk '$1=="namespace" && $2=="Scale" {scope="Scale."}
     $1=="end" && $2=="Scale" {scope=""}
     $1=="def" || $1=="structure" {print "#print Lumen.Saving."scope $2}
     $1=="theorem" {print "#check Lumen.Saving."scope $2; print "#print axioms Lumen.Saving."scope $2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
