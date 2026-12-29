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
indexed=$(source_dir indexed-tests c33706c267a38bfd9df2536a1982aecbca25d24a)
taylor=$(source_dir masked-taylor df327b2fb85b18e49670bc6298bc810d912f3b89)
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$indexed"/*.lean "$taylor"/*.lean "$here"/../{absolute-drift,tuple-loss,avoidance-law,signed-sums,moving-centres,fine-density,final-hits,legal-completions}/*.lean "$here"/../continued-draw/*.lean "$here"/../narrow-words/*.lean "$here"/*.lean "$here"/../adjacent-draws/*.lean "$here"/../projected-draw/*.lean "$here"/../bin-signs/*.lean "$here"/../line-energy/*.lean
           "$here"/../offset-words/{Lifts,Lines}.lean)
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
check_modules SignedSize Slack Centers Terms Records ViaDraw
cd "$here/../moving-centres"
check_modules Variation Coordinates CentreStep LastHits DrawStep SignedStep
cd "$here/../tuple-loss"
check_modules TupleMean TupleEvents TupleOverlap TupleHits TupleLoss TupleDrift TupleRate
cd "$here/../absolute-drift"
check_modules AbsoluteStep AbsoluteMean AbsoluteDrift
cd "$indexed"
check_modules UniformTest BinTest WordTest IndexedFamily SlotInputs IndexedDrift
cd "$taylor"
check_modules ExpStep MaskedMean TaylorRate OneSlot RootBound
cd "$here"
check_modules RootAverage SumSlots SlotProof DepthStep Schedules
cat > "$out/Audit.lean" <<'LEAN'
import Schedules
open Lumen.Average
#print Lumen.Family.Slot
#print Lumen.Law.observed
#print Lumen.Moving.changes
#print Lumen.Moving.originalSum
#print Lumen.Moving.Estimate
#print Lumen.Indexed.family
#print Lumen.Indexed.discrepancy
#print Lumen.Taylor.coeff
#print nu
#print potential
#print integrand
#print PerSlot
#print Conditions
#print Data
#print Step
#check Lumen.Adjacent.root_agree
#check Lumen.Moving.variable_estimate
#check Lumen.Moving.fixed_estimate
#check Lumen.Taylor.slot_bound
#check potential_eq
#check lower_agree
#check observed_slot
#check discrepancy_eq
#check fixed
#check growing_step
#check schedule
#check budget
#check original
#check sum_root
#check sum_changes
#check local_bound
#check bound_T
#check six
#check fixed_record
#check growing_record
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Average."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
