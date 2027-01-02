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
sources+=("$here/../translated-test" "$here/../sample-shift" "$here/../paired-replacement")
sources+=("$here/../bin-signs" "$here/../clean-redraw" "$here/../clean-step")
sources+=("$here/../stable-endpoint" "$here/../uniform-transfer")
sources+=("$here/../full-heads" "$here/../selected-masks" "$here/../cube-lifts" "$here/../grid-rows")
sources+=("$here/../wide-count" "$here/../grid-size" "$here/../grid-start")
sources+=("$here/../parent-phases" "$here/../weighted-parents" "$here/../phase-intervals" "$here/../first-level")
add_pr() {
  local name="$1" rev="$2" number="$3" file="$4" path="$here/../$1"
  if [[ ! -f "$path/$file.lean" ]]; then
    if ! git -C "$here" cat-file -e "$rev^{commit}" 2>/dev/null; then
      git -C "$here" fetch --no-tags https://github.com/wasabipesto-bot/niceness-conjectures.git "refs/pull/$number/head"
    fi
    git -C "$here/../../.." archive "$rev" -- "contrib/lumen/$name" | tar -x -C "$out"
    path="$out/contrib/lumen/$name"
  fi
  sources+=("$path")
}
add_pr moving-thresholds 4a69290e7263b58c30d2b25d72f8ce8971b47e81 354 MTRobust
add_pr curved-units 184280ca59d9be8dd3c73bf582612fb0f813f256 356 CUPiece
add_pr first-mass 10719b7888fc6b714553866d1403ee82d181025c 358 FMRecord
add_pr first-clean 9afe767dddd4b10b8f28ac0d2e31d2395bc63ad8 360 FCClean
sources+=("$here")
# As in C4.41, extract the join declarations from the vendored audit.
bash "$here/../full-heads/extract.sh" | sed '$d' > "$out/Pinned.lean"
src="$here/../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures"
sed -n '104,110p' "$src/Statements.lean" >> "$out/Pinned.lean"
echo 'end Niceness' >> "$out/Pinned.lean"
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(for src in "${sources[@]}" "$out"; do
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
check_modules 32 GSChoice GSScale GSFloor GSRecord GSLink
check_modules 33 GDPoints GDInterval GDRank GDPartition GDCount GDStart
check_modules 34 PPCurve PPMotion PPStrip PPTest PPRecord
check_modules 35 WPGram WPFar WPRow WPPrefix WPIntervals WPBound WPPeak WPScale
check_modules 36 PIKernel PIArc PIUpper PIDiscrepancy PIParents PIException PIRecord PIEndpoints PIAll
check_modules 37 FLBend FLScale FLMode FLCount
check_modules 38 MTBands MTCuts MTBound MTTest MTCount MTRobust
check_modules 39 CUModel CUCells CUCompare CUPowers CUUnit CUPiece
check_modules 40 FMSum FMEnd FMBand FMRound FMLower FMRecord
check_modules 41 FCSpan FCUnit FCBand FCPair FCLabels FCClean
check_modules 42 FVEnds FVInterval FVLength FVEvent FVMass FVGrid
cat > "$out/Audit.lean" <<'LEAN'
import FVGrid
#print Lumen.FirstMass.threshold
#print Lumen.FirstClean.clean
#print Lumen.FirstClean.sq
#print Lumen.FirstClean.cb
#print Lumen.FirstClean.digit
#print Lumen.GridStart.clean
#print Lumen.GridStart.band
#print Lumen.GridStart.fraction
#print Lumen.Endpoint.letter
#print Lumen.UniformTransfer.written
#print Lumen.UniformTransfer.event
#print Lumen.NearVertex.sample
#print Lumen.GridRows.good
#print Lumen.GridRows.wide
#check Lumen.FirstClean.clean_count
#check Lumen.GridStart.proportions
LEAN
awk '$1=="def" || $1=="structure" {print "#print Lumen.FirstVolume."$2}
     $1=="theorem" {print "#check Lumen.FirstVolume."$2; print "#print axioms Lumen.FirstVolume."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
