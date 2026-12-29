#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$here"/../{absolute-drift,tuple-loss,avoidance-law,signed-sums,moving-centres,fine-density,final-hits,legal-completions}/*.lean "$here"/../continued-draw/*.lean "$here"/../narrow-words/*.lean "$here"/*.lean "$here"/../adjacent-draws/*.lean "$here"/../projected-draw/*.lean "$here"/../bin-signs/*.lean "$here"/../line-energy/*.lean
           "$here"/../offset-words/{Lifts,Lines}.lean)
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "${sources[@]}" | sort -u)
  lake exe cache get "${modules[@]}"
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_modules() {
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
cd "$here/../offset-words"
check_modules Lifts Lines
cd "$here/../line-energy"
check_modules Energy Directions Compare Starts Projection Larger Boxes Reindex Joint Cost Bound Ranges Original
cd "$here/../bin-signs"
check_modules Split Rows Weights Letters Transfer Offsets Mixture Deadlines Bridge Timed
cd "$here/../projected-draw"
check_modules PathMass Readout Choices Remaining RadixDraw Killed LiftsLaw TestsLaw Equation PrefixLaw Indicated RatesLaw
cd "$here/../adjacent-draws"
check_modules Match Couple RootPair Shared OneLetter Both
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
check_modules SignedSize Slack Centers Terms
cd "$here/../moving-centres"
check_modules Variation Coordinates CentreStep LastHits DrawStep
cd "$here/../tuple-loss"
check_modules TupleMean TupleEvents TupleOverlap TupleHits TupleLoss TupleDrift TupleRate
cd "$here/../absolute-drift"
check_modules AbsoluteStep AbsoluteMean AbsoluteDrift
cd "$here"
check_modules ExpStep MaskedMean TaylorRate OneSlot RootBound
cat > "$out/Audit.lean" <<'LEAN'
import RootBound
open Lumen.Taylor
#print Lumen.Moving.contribution
#print Lumen.Moving.dev
#print Lumen.Moving.change
#print Lumen.Continue.mask
#print Lumen.Tuple.av
#print Lumen.Absolute.ChargeBound
#print Lumen.Absolute.coarse
#print Lumen.Absolute.constant
#print deltaPay
#print clip
#print remainder
#print coeff
#print Small
#print FineInputs
#check Lumen.Absolute.earlier_block
#check Lumen.Absolute.four
#check Real.abs_exp_sub_one_le
#check Real.abs_exp_sub_one_sub_id_le
#check local_error
#check scalar
#check masked_linear
#check absorb
#check from_means
#check weighted
#check temperature
#check slot_bound
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Taylor."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
