#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
first="$here/../first-derivative"
second="$here/../second-derivative"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
fj="$here/../fejer"
if [[ ! -f "$fj/FJVertex.lean" ]]; then
  git -C "$here/../../.." archive 289dfac0beba4d02ff80f21a186eed6371dd27e4 \
    -- contrib/lumen/fejer | tar -x -C "$out"
  fj="$out/contrib/lumen/fejer"
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$first"/*.lean "$second"/*.lean "$fj"/*.lean | sort -u)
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
check_modules SDSpacing SDBands SDDiscrete SDMean SDVariation SDTest
cd "$fj"
check_modules FJWave FJLower FJExpansion FJCount FJSums FJQuadratic FJVertex
cd "$here"
check_modules VSGeometry VSCover VSSmall VSScale VSFourier VSCount
cat > "$out/Audit.lean" <<'LEAN'
import VSCount
#print Lumen.Fejer.Near
#print Lumen.Fejer.vertex
#print Lumen.Fejer.cost
#check Lumen.Fejer.vertex_count
LEAN
awk '$1=="def" {print "#print Lumen.Shell."$2}
     $1=="theorem" {print "#check Lumen.Shell."$2; print "#print axioms Lumen.Shell."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
