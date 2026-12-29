#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
bash "$here/../full-heads/extract.sh" > "$out/Pinned.lean"
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$out/Pinned.lean" | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
(cd "$out" && "$compiler" -DwarningAsError=true -o Pinned.olean Pinned.lean)
cd "$here"
for name in DeepReadout DeepSweep DeepZones DeepFit DeepCount DeepStages DeepTrial; do
  echo "Checking $name"
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import DeepTrial
open Lumen.Deep
#print Niceness.joinWindow
#print Niceness.lowDigits
#print Niceness.dig
#print W
#print Sweep
#print Bins
#print fiber
#print passes
#check window
#check low_power
#check suffix_sweep
#check shift_sweep
#check parameters
#check fiber_size
#check deep_trial
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Deep."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
