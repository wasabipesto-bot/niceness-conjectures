#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
link=${LINK:-0}
if [[ $link == 1 ]]; then
wide="$here/../wide-count"
if [[ ! -f "$wide/WCRecord.lean" ]]; then
  git -C "$here/../../.." archive a6873ebae0ac02843e605d380613f91ac6ca8534 contrib/lumen/wide-count | tar -xf - -C "$out"
  wide="$out/contrib/lumen/wide-count"
fi
sources=("$here/../first-derivative" "$here/../second-derivative")
sources+=("$here/../fejer" "$here/../vertex-shell" "$here/../near-vertex" "$here/../far-intervals")
sources+=("$here/../shell-energy" "$here/../dyadic-energy")
sources+=("$here/../finite-saving" "$here/../polynomial-tests")
sources+=("$here/../boundary-strips" "$here/../finite-smoothing" "$here/../product-smoothing")
sources+=("$here/../smoother-spectrum" "$here/../parent-cancellation" "$here/../digit-centering")
sources+=("$here/../translation-square")
sources+=("$here/../sampled-diagonal" "$here/../high-lags")
sources+=("$here/../translated-test" "$here/../sample-shift" "$here/../paired-replacement")
sources+=("$here/../bin-signs" "$here/../clean-redraw" "$here/../clean-step")
sources+=("$here/../stable-endpoint" "$here/../uniform-transfer")
# Before #338 merges, make its exact commit available locally.
grid="$here/../grid-rows"
if [[ ! -f "$grid/GRRecord.lean" ]]; then
  git -C "$here/../../.." archive b7f95f183ead082a6fe1b7051bf054065e19a78c contrib/lumen/grid-rows | tar -xf - -C "$out"
  grid="$out/contrib/lumen/grid-rows"
fi
sources+=("$here/../full-heads" "$here/../selected-masks" "$here/../cube-lifts" "$grid" "$wide" "$here")
# As in C4.41, extract the join declarations from the vendored audit.
bash "$here/../full-heads/extract.sh" | sed '$d' > "$out/Pinned.lean"
src="$here/../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures"
sed -n '104,110p' "$src/Statements.lean" >> "$out/Pinned.lean"
echo 'end Niceness' >> "$out/Pinned.lean"
else
  sources=("$here")
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(for src in "${sources[@]}"; do
    awk '/^import Mathlib\./ {print $2}' "$src"/*.lean
  done | sort -u)
  if [[ $link == 1 ]]; then
    mapfile -t extra < <(awk '/^import Mathlib\./ {print $2}' "$out/Pinned.lean")
    modules+=("${extra[@]}")
  fi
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
if [[ $link == 1 ]]; then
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
check_modules 22 Split Rows Weights Letters
check_modules 23 CRMean CRAtom CRSigns CRRecord
check_modules 22 Transfer Offsets
check_modules 24 CSClean CSSlice CSCount CSAddress CSChild CSMean CSRecord
check_modules 25 EPCarry EPChange EPGrid EPLoss EPFactor
check_modules 26 UTLetters UTSum UTEvent UTNorm UTRate UTGrid UTBound UTRecord
(cd "$out" && "$compiler" -DwarningAsError=true -o Pinned.olean Pinned.lean)
check_modules 27 Join Mass
check_modules 28 Selected
check_modules 29 LiftsGrid Pick Product
check_modules 30 GRPlaces GRLetters GRTranslate GRSample GRRows GRRecord
check_modules 31 WCReserve WCSum WCCount WCRecord
fi
names=(GSChoice GSScale GSFloor GSRecord)
if [[ $link == 1 ]]; then names+=(GSLink); fi
check_modules "$((${#sources[@]}-1))" "${names[@]}"
echo "import ${names[-1]}" > "$out/Audit.lean"
if [[ $link == 1 ]]; then
  cat >> "$out/Audit.lean" <<'LEAN'
#print Lumen.GridRows.density
#print Lumen.GridRows.stride
#print Lumen.WideCount.rowsNeeded
#print Lumen.WideCount.share
#print Lumen.WideCount.increments
#print Lumen.Cube.prefixCount
#check Lumen.WideCount.wide_lower
#check Lumen.GridRows.input_two
LEAN
fi
awk '$1=="def" {print "#print Lumen.GridSize."$2}
     $1=="theorem" {print "#check Lumen.GridSize."$2; print "#print axioms Lumen.GridSize."$2}' "${names[@]/%/.lean}" >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
