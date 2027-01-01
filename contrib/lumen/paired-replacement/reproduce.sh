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
# For a checkout predating either merge, use its exact PR commit.
pr_source() {
  local topic=$1 sha=$2 entry=$3 dir="$here/../$1"
  if [[ ! -f "$dir/$entry.lean" ]]; then
    git -C "$here/../../.." archive "$sha" "contrib/lumen/$topic" | tar -xf - -C "$out"
    dir="$out/contrib/lumen/$topic"
  fi
  sources+=("$dir")
}
pr_source translated-test 92182822810534f4b88e87cd4ceb8cbe80cdb207 TTRecord
pr_source sample-shift cd51f47ba4fbebcc8756ec0e9e9ea21b7e6b73fc SHRecord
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
check_modules 19 TTFloor TTScales TTModes TTSpectrum TTRecord
check_modules 20 SHEnds SHGeometry SHPrefix SHPoint SHAverage SHCompare SHRecord
check_modules 21 PRLoss PRRecord
cat > "$out/Audit.lean" <<'LEAN'
import PRRecord
#print Lumen.DigitCenter.UnitTest
#print Lumen.ProductTest.Flat
#print Lumen.DigitCenter.differenceTest
#print Lumen.DigitCenter.residual
#print Lumen.DigitCenter.address
#print Lumen.DigitCenter.average
#print Lumen.DigitCenter.child
#print Lumen.Shift.digits
#print Lumen.Shift.bounded
#print Lumen.Shift.W
#print Lumen.PolyTest.torus
#print Lumen.PolyTest.curve
#print Lumen.NearVertex.window
#print Lumen.NearVertex.sample
#print Lumen.Sampled.empirical
#print Lumen.Saving.level
#print Lumen.Saving.splitIndex
#print Lumen.Translated.steps
#check Lumen.DigitCenter.prepared_test
#check Lumen.Translated.step_size
#check Lumen.Shift.translation
#check Lumen.Translated.translated_test
#check Lumen.Replacement.root_loss
#check Lumen.Replacement.combine
#check Lumen.Replacement.paired
#print axioms Lumen.Replacement.root_loss
#print axioms Lumen.Replacement.combine
#print axioms Lumen.Replacement.paired
LEAN
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
