#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
first="$here/../first-derivative"
second="$here/../second-derivative"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$first"/*.lean "$second"/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_modules() {
  local name
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
cd "$first"
check_modules KLStrip KLCoefficient KLTelescope KLDiscrete KLMean KLGrid
cd "$second"
check_modules SDSpacing SDBands SDDiscrete SDMean SDVariation SDTest SDGrid
cd "$here"
check_modules NVGrid NVGeometry NVOff NVCentral NVOuter NVCubic NVWindow NVNear
cat > "$out/Audit.lean" <<'LEAN'
import NVNear
open Lumen.KL
#print phase
#print speed
#print bend
#print wave
#print spanGrid
#check shifted_grid
#check Lumen.Second.grid_sum
LEAN
awk '$1=="def" {print "#print Lumen.NearVertex."$2}
     $1=="theorem" {print "#check Lumen.NearVertex."$2; print "#print axioms Lumen.NearVertex."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
