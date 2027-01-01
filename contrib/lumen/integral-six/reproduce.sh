#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
sources=("$here/../first-derivative" "$here/../second-derivative")
sources+=("$here/../fejer" "$here/../vertex-shell" "$here/../near-vertex" "$here/../far-intervals")
sources+=("$here/../shell-energy" "$here/../dyadic-energy")
sources+=("$here/../finite-saving" "$here/../polynomial-tests")
sources+=("$here/../boundary-strips" "$here/../finite-smoothing" "$here/../product-smoothing")
sources+=("$here/../smoother-spectrum" "$here/../parent-cancellation" "$here/../digit-centering")
sources+=("$here/../translation-square")
sources+=("$here/../sampled-diagonal" "$here/../high-lags")
sources+=("$here/../translated-test")
# Pending prerequisites, extracted only from local objects into this temporary build.
include_topic() {
  local topic=$1 commit=$2
  if [[ -f "$here/../$topic/$3.lean" ]]; then
    sources+=("$here/../$topic")
  else
    git -C "$here/../../.." archive "$commit" -- "contrib/lumen/$topic" | tar -x -C "$out"
    sources+=("$out/contrib/lumen/$topic")
  fi
}
include_topic integral-mean bf707da8b32fd032d0f3c4df982fba5e5c69ce63 IMRecord
include_topic continuous-time a9ae1ed12c440583f3ac76398a8c28ad063955be CTRecord
include_topic continuous-response 546419cad3a038de98b81bdbaca1dd830ea47ef2 CRRecord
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
check_modules 2 FJWave FJLower FJExpansion FJCount FJSums FJQuadratic FJVertex
check_modules 3 VSGeometry VSCover VSSmall VSScale VSFourier VSCount
check_modules 4 NVGrid NVGeometry NVOff NVCentral NVOuter NVCubic NVWindow NVNear
check_modules 5 FIPartition FICurvature FISplit FIRanks FIMode
check_modules 6 SEShell SECombine SEFactors SEBound
check_modules 7 DEPartition DESum DEBound
check_modules 8 FSGrid FSRoots FSTerms FSFinite FSBase FSRecord
check_modules 9 PTOrtho PTParseval PTLocal PTWeights PTGrid PTTest
check_modules 10 BSMode BSCount BSUnion BSRecord
check_modules 11 SMGrid SMWeights SMMove SMAway SMDominate SMTail SMScale
check_modules 12 PSWeights PSMove PSCells PSLocal PSAverage PSGrid
check_modules 13 SSPairs SSLine SSTensor SSFormula SSBounds
check_modules 14 PCGrid PCBessel PCDecompose PCPhase PCSum PCScale
check_modules 15 DCAddress DCResidual DCNodes DCVariance DCMesh DCRecord
check_modules 16 TSPhase TSSquare TSMean TSUnit TSFrozen
check_modules 17 STMove STLocal STCell STBoth STScale STRecord
check_modules 18 HLShape HLStrip HLCurve HLWindow HLSingle HLTotal HLResponse
check_modules 19 TTFloor TTScales TTModes TTSpectrum
check_modules 20 IMWave IMSquare IMGrid IMRecord
check_modules 21 CTWeights CTMid CTIntegral CTDiagonal CTScale CTRecord
check_modules 22 CRGrid CRAverage CRBound CRRate CRRecord
check_modules 23 ISSpace ISEnergy ISRecord
cat > "$out/Audit.lean" <<'LEAN'
import ISRecord
#print Lumen.IntegralMean.square
#print Lumen.PolyTest.poly
#print Lumen.Translate.pulse
#print Lumen.Translate.move
#print Lumen.Translate.slope
#print Lumen.ContinuousTime.uniform
#print Lumen.ContinuousTime.timeSpectrum
#print Lumen.ContinuousResponse.continuousPower
#check Lumen.IntegralMean.poly_mean
#check Lumen.Translate.power_poly
#check Lumen.ContinuousTime.time_mean
#check Lumen.ContinuousResponse.high
#print Lumen.Translated.Params
#print Lumen.DigitCenter.UnitTest
#print Lumen.ProductTest.Flat
#print Lumen.DigitCenter.differenceTest
#print Lumen.Smoothing.meshSize
#print Lumen.ProductTest.smooth
#print Lumen.PolyTest.curve
#print Lumen.NearVertex.window
#print Lumen.NearVertex.sample
#print Lumen.Saving.level
#print Lumen.Saving.cutoff
#print Lumen.Saving.splitIndex
#print Lumen.Parent.radius
#print Lumen.Sampled.realAvg
#print Lumen.Sampled.response
#print Lumen.HighLag.response
#print Lumen.Translate.meanShift
#print Lumen.Sampled.spectrum
#print Lumen.Sampled.empirical
#check Lumen.DigitCenter.prepared_test
#check Lumen.HighLag.saving
#check Lumen.Sampled.on_sample
#check Lumen.Sampled.bounded_test
LEAN
awk '$1=="def" || $1=="abbrev" {print "#print Lumen.IntegralSix."$2}
     $1=="theorem" {print "#check Lumen.IntegralSix."$2; print "#print axioms Lumen.IntegralSix."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
