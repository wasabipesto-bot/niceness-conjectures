#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
kl="$here/../first-derivative"
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$kl"/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
check_modules() {
  local name
  cd "$1"
  shift
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
check_modules "$kl" KLStrip KLCoefficient KLTelescope KLDiscrete KLMean
check_modules "$here" PPCurve PPMotion PPStrip PPTest PPRecord
cat > "$out/Audit.lean" <<'LEAN'
import PPRecord
#print Lumen.KL.wave
#print Lumen.KL.point
#print Lumen.KL.between
#check Lumen.KL.first_derivative
#print Lumen.ParentPhases.Curved
#print Lumen.ParentPhases.Span
#check Lumen.ParentPhases.Span.sep_bounds
#check Lumen.ParentPhases.Span.inside
#check Lumen.ParentPhases.Span.strip
#check Lumen.ParentPhases.Span.falls
#print axioms Lumen.ParentPhases.Span.sep_bounds
#print axioms Lumen.ParentPhases.Span.inside
#print axioms Lumen.ParentPhases.Span.strip
#print axioms Lumen.ParentPhases.Span.falls
LEAN
awk '$1=="def" {print "#print Lumen.ParentPhases."$2}
     $1=="theorem" && $2 !~ /^(sep_bounds|inside|strip|falls)$/ {print "#check Lumen.ParentPhases."$2; print "#print axioms Lumen.ParentPhases."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
