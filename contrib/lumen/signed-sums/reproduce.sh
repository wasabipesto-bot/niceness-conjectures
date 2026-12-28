#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
draw=${2:-"$here/../projected-draw"}
if [[ -d "$draw" ]]; then
  draw=$(cd "$draw" && pwd)
elif (( $# > 1 )); then
  echo "Second argument must be the projected-draw directory" >&2
  exit 1
else
  draw=
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$here"/*.lean "$here"/../bin-signs/*.lean "$here"/../line-energy/*.lean
           "$here"/../offset-words/{Lifts,Lines}.lean)
  if [[ -n "$draw" ]]; then sources+=("$draw"/*.lean); fi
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
cd "$here"
check_modules SignedSize Slack Centers Terms Records Growth
cat > "$out/Audit.lean" <<'LEAN'
import Growth
open Lumen.Family
#print Slot
#print Test
#print term
#print center
#print Ready
#print Depth
#check count
#check schedule_ok
#check original
#check growing
#check sufficient
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Family."$2}' \
  SignedSize.lean Slack.lean Centers.lean Terms.lean Records.lean Growth.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
if [[ -n "$draw" ]]; then
  cd "$draw"
  check_modules PathMass Readout Choices Remaining RadixDraw Killed LiftsLaw TestsLaw Equation
  cd "$here"
  check_modules ViaDraw
  cat > "$out/DrawAudit.lean" <<'LEAN'
import ViaDraw
open Lumen.Family
#print pairedGap
#check signed_original
#check signed_variable
LEAN
  awk '$1=="theorem" {print "#print axioms Lumen.Family."$2}' ViaDraw.lean >> "$out/DrawAudit.lean"
  (cd "$out" && "$compiler" -DwarningAsError=true DrawAudit.lean)
else
  echo "For the optional draw identification give the projected-draw directory as argument 2."
fi
python3 -B check.py
