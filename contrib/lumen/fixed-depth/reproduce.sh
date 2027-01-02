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
sources+=("$here/../boundary-strips" "$here/../finite-smoothing")
sources+=("$here/../product-smoothing" "$here/../smoother-spectrum")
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
add_pr slow-children a06ef9f53ddc4ea89052eddd9e6bd31b8b26fcc0 364 SCMask
add_pr fast-children 6397809b5397ce4a8794951d9ba79fb29f08a488 366 FAPair
add_pr first-mass 10719b7888fc6b714553866d1403ee82d181025c 358 FMRecord
add_pr first-clean 9afe767dddd4b10b8f28ac0d2e31d2395bc63ad8 360 FCClean
add_pr child-match c18b6b8461db9f5b734d37cb91ca9c61173b05ef 368 CMJoint
add_pr child-repeats 379814becc80ce3052ae3b47fd846c5b1424d5cd 370 CRPRecord
sources+=("$here/../long-portions")
add_pr split-gap 393f253e8a6c78d709892a1f0066089d9ab109eb 374 SGStrip
add_pr parent-count 26eb5e20dfd6f360cf509dfde682b03c9c5def5b 376 PCLevel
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
check_modules 14 PPCurve PPMotion PPStrip PPTest PPRecord
check_modules 15 WPGram WPFar WPRow WPPrefix WPIntervals WPBound WPPeak WPScale
check_modules 16 PIKernel PIArc PIUpper PIDiscrepancy PIParents PIException PIRecord PIEndpoints PIAll
check_modules 17 FLBend FLScale FLMode FLCount
check_modules 18 MTBands MTCuts MTBound MTTest MTCount MTRobust
check_modules 19 CUModel CUCells CUCompare CUPowers CUUnit CUPiece
check_modules 20 SCGap SCFit SCSlope SCGraph SCWeighted SCRecord SCMask
check_modules 21 FAFreeze FAArc FAWeight FAAllowed FAMargin FAPair
check_modules 22 FMSum FMEnd FMBand FMRound FMLower FMRecord
check_modules 23 FCSpan FCUnit FCBand FCPair FCLabels FCClean
check_modules 24 CMTurn CMCover CMLabel CMCount CMJoint
check_modules 25 CRPChord CRPStarts CRPLoss CRPFresh CRPRecord
check_modules 26 LPShape LPRound LPCover LPChild LPRecord
check_modules 27 SGStrip SGCount SGGuard SGStart
check_modules 28 PCLevel PCRows PCPullback PCPairs PCAdvance PCSeeds
check_modules 29 FDScale FDTree FDQuota
cat > "$out/Audit.lean" <<'LEAN'
import FDQuota
#print Lumen.ParentCount.Family
#print Lumen.ParentCount.Budget
#print Lumen.ParentCount.advance
#print Lumen.ParentCount.Edge
#print Lumen.ParentCount.nextNode
#check Lumen.ParentCount.start_count
#check Lumen.ParentCount.grow
LEAN
awk '$1=="def" || $1=="structure" || $1=="inductive" {print "#print Lumen.FixedDepth."$2}
     $1=="theorem" {print "#check Lumen.FixedDepth."$2; print "#print axioms Lumen.FixedDepth."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
