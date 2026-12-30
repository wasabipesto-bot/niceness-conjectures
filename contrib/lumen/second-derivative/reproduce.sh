#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
first="$here/../first-derivative"
if [[ ! -f "$first/KLGrid.lean" ]]; then
  git -C "$here/../../.." archive 0434b3ae951863e42fd583d1ef327598b7eedadc \
    -- contrib/lumen/first-derivative | tar -x -C "$out"
  first="$out/contrib/lumen/first-derivative"
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$first"/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_module() {
  echo "Checking $1"
  "$compiler" -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
cd "$first"
for name in KLStrip KLCoefficient KLTelescope KLDiscrete KLMean KLGrid; do
  check_module "$name"
done
cd "$here"
for name in SDSpacing SDBands SDDiscrete SDMean SDVariation SDTest SDGrid; do
  check_module "$name"
done
cat > "$out/Audit.lean" <<'LEAN'
import SDGrid
open Lumen.KL
#print wave
#print point
#print between
#print phase
#print speed
#print bend
#print spanGrid
#check first_difference
#check sample_slope
#check exists_hasDerivAt_eq_slope
#check Set.OrdConnected.image_hasDerivWithinAt
LEAN
awk '$1=="def" {print "#print Lumen.Second."$2}
     $1=="theorem" {print "#check Lumen.Second."$2; print "#print axioms Lumen.Second."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
