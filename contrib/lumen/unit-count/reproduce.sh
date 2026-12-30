#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
budget="$here/../delayed-budget"
taildir="$here/../exceptional-sum"
initial="$here/../initial-potential"
massdir="$here/../initial-mass"
if [[ ! -d "$massdir" ]]; then
  git -C "$here/../../.." archive 3ae2f377a3878d04a99a9154f7270d29c0bb4685 -- contrib/lumen/initial-mass | tar -x -C "$out"
  massdir="$out/contrib/lumen/initial-mass"
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$massdir"/*.lean "$initial"/*.lean "$taildir"/*.lean "$budget"/*.lean "$here"/../{indexed-tests,masked-taylor,signed-average}/*.lean "$here"/../{absolute-drift,tuple-loss,avoidance-law,signed-sums,moving-centres,fine-density,final-hits,legal-completions}/*.lean "$here"/../continued-draw/*.lean "$here"/../narrow-words/*.lean "$here"/*.lean "$here"/../adjacent-draws/*.lean "$here"/../projected-draw/*.lean "$here"/../bin-signs/*.lean "$here"/../line-energy/*.lean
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
cd "$initial"
check_modules ZeroLetter WordDeficit EarlyDeviation EarlyWeight DepthScale InitialAverage MassBridge ScaleInputs InitialRecords OrdinaryEmpty
cd "$massdir"
check_modules ModLifts LiftDigits DigitTests BadChildren RootFailures EarlyMass MassRange FirstEstimate
cd "$here"
check_modules UnitWeights UnitResidues UnitClasses UnitDepth UnitUnbounded
cat > "$out/Audit.lean" <<'LEAN'
import UnitUnbounded
open Lumen.UnitCount
set_option pp.funBinderTypes true
#print Lumen.Energy.rep
#print Lumen.Bins.weight
#print Lumen.Bins.available
#print Lumen.Law.used
#print Lumen.Law.legal
#print Lumen.Law.fresh
#print Lumen.Law.mass
#print Lumen.Average.nu
#print Lumen.Tail.total
#print Lumen.Taylor.coeff
#print Lumen.Family.block
#print Lumen.UnitCount.sample
#print Lumen.UnitCount.clean
#print Lumen.UnitCount.eta
#print Lumen.UnitCount.letter
#print Lumen.UnitCount.good
#print Lumen.UnitCount.classes
#print Lumen.UnitCount.depth
#check Lumen.Bins.falling
#check Lumen.Law.count_part
#check Lumen.Law.read_digit
#check Lumen.Start.compatible
#check Lumen.Start.fixed
#check Lumen.Start.growing
LEAN
awk '$1=="theorem" {print "#check Lumen.UnitCount."$2; print "#print axioms Lumen.UnitCount."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
