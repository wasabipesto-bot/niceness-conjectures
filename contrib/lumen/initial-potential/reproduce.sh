#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
# In a pre-merge checkout, use the exact PR objects if available locally.
source_dir() {
  local topic=$1 sha=$2
  if [[ -d "$here/../$topic" ]]; then
    printf '%s\n' "$here/../$topic"
  else
    git -C "$here/../../.." archive "$sha" -- "contrib/lumen/$topic" | tar -x -C "$out"
    test -d "$out/contrib/lumen/$topic" || return 1
    printf '%s\n' "$out/contrib/lumen/$topic"
  fi
}
budget=$(source_dir delayed-budget be6c255f99b05da6532ee66b4e3591c5252c6498)
taildir=$(source_dir exceptional-sum 52bc3ee429a2d18957a366f38fd854c93997771e)
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$taildir"/*.lean "$budget"/*.lean "$here"/../{indexed-tests,masked-taylor,signed-average}/*.lean "$here"/../{absolute-drift,tuple-loss,avoidance-law,signed-sums,moving-centres,fine-density,final-hits,legal-completions}/*.lean "$here"/../continued-draw/*.lean "$here"/../narrow-words/*.lean "$here"/*.lean "$here"/../adjacent-draws/*.lean "$here"/../projected-draw/*.lean "$here"/../bin-signs/*.lean "$here"/../line-energy/*.lean
           "$here"/../offset-words/{Lifts,Lines,Potential,Budget}.lean)
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "${sources[@]}" | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_modules() {
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
cd "$here/../offset-words"
check_modules Lifts Lines Potential Budget
cd "$here/../line-energy"
check_modules Energy Directions Compare Starts Projection Larger Boxes Reindex Joint Cost Bound Ranges Original
cd "$here/../bin-signs"
check_modules Split Rows Weights Letters Transfer Offsets Mixture Deadlines Bridge Timed
cd "$here/../projected-draw"
check_modules PathMass Readout Choices Remaining RadixDraw Killed LiftsLaw TestsLaw Equation PrefixLaw Indicated RatesLaw
cd "$here/../adjacent-draws"
check_modules Match Couple RootPair Shared OneLetter Both Survival Sharp CompareLaw Discrepancy MassLoss
cd "$here/../continued-draw"
check_modules FreeLetter FreePair FreeRun Cap Survive OldPayoff Across
cd "$here/../narrow-words"
check_modules Classes Packing Estimates Tests Loss Completion
cd "$here/../final-hits"
check_modules Likelihood Proposal ExactHit Comparison FinalHits
cd "$here/../fine-density"
check_modules BinRoom Ratios FineLaw
cd "$here/../legal-completions"
check_modules LastLetter PackingPair PairBounds
cd "$here/../avoidance-law"
check_modules PathEvent EventLaw ScaleCount CountLaw RelativeHit Avoidance
cd "$here/../signed-sums"
check_modules SignedSize Slack Centers Terms Records ViaDraw
cd "$here/../moving-centres"
check_modules Variation Coordinates CentreStep LastHits DrawStep SignedStep
cd "$here/../tuple-loss"
check_modules TupleMean TupleEvents TupleOverlap TupleHits TupleLoss TupleDrift TupleRate
cd "$here/../absolute-drift"
check_modules AbsoluteStep AbsoluteMean AbsoluteDrift
cd "$here/../indexed-tests"
check_modules UniformTest BinTest WordTest IndexedFamily SlotInputs IndexedDrift
cd "$here/../masked-taylor"
check_modules ExpStep MaskedMean TaylorRate OneSlot RootBound
cd "$here/../signed-average"
check_modules RootAverage SumSlots SlotProof DepthStep Schedules
cd "$budget"
check_modules SignedCharge AverageCharge ScheduleCost Recurrence Iteration RecordsBound Growth
cd "$taildir"
check_modules BinTail OriginalLoss SumLoss MassRoom MassSteps MassRecords ExponentialCost TotalCost RemainingMass
cd "$here"
check_modules ZeroLetter WordDeficit EarlyDeviation EarlyWeight DepthScale InitialAverage MassBridge ScaleInputs InitialRecords OrdinaryEmpty
cat > "$out/Audit.lean" <<'LEAN'
import OrdinaryEmpty
open Lumen.Initial
#print Lumen.Family.Test
#print Lumen.Family.center
#print Lumen.Moving.value
#print Lumen.Moving.amp
#print Lumen.Indexed.family
#print Lumen.Indexed.Ready
#print Lumen.Indexed.word
#print Lumen.Indexed.vacant
#print Lumen.Absolute.ChargeBound
#print Lumen.Taylor.coeff
#print Lumen.Taylor.stepSize
#print Lumen.Family.block
#print Lumen.Family.Depth
#print Lumen.Family.Ready
#print Lumen.Average.Data
#print Lumen.Law.mass
#print Lumen.Average.nu
#print Lumen.Average.potential
#print Lumen.Delayed.A
#print Lumen.Tail.total
#print deficit
#print Compatible
#print Short
#print firstDepth
#print emptyTest
#check Lumen.Narrow.internal
#check Lumen.Absolute.earlier_block
#check Lumen.Law.next_mass
#check Lumen.Family.schedule_ok
#check Lumen.Tail.fixed_remaining
#check Lumen.Tail.growing_remaining
LEAN
awk '$1=="theorem" {print "#check Lumen.Initial."$2; print "#print axioms Lumen.Initial."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
