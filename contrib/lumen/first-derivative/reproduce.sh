#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
cd "$here"
for name in KLStrip KLCoefficient KLTelescope KLDiscrete KLMean KLGrid KLEquality; do
  echo "Checking $name"
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import KLGrid
import KLEquality
open Lumen.KL
#check exists_hasDerivAt_eq_slope
#check Real.le_tan
LEAN
awk '$1=="def" {print "#print Lumen.KL."$2}
     $1=="theorem" {print "#check Lumen.KL."$2; print "#print axioms Lumen.KL."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
