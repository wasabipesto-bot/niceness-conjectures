#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
kl="$here/../first-derivative"
pp="$here/../parent-phases"
if [[ ! -f "$pp/PPRecord.lean" ]]; then
  pin=8da0129864704f98b38dcdd264ad2e5653268c95
  if ! git -C "$here" cat-file -e "$pin^{commit}" 2>/dev/null; then
    git -C "$here" fetch --no-tags https://github.com/wasabipesto-bot/niceness-conjectures.git refs/pull/346/head
  fi
  git -C "$here/../../.." archive "$pin:contrib/lumen/parent-phases" --prefix=parent-phases/ | tar -x -C "$out"
  pp="$out/parent-phases"
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$kl"/*.lean "$pp"/*.lean | sort -u)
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
check_modules "$pp" PPCurve PPMotion PPStrip PPTest PPRecord
check_modules "$here" WPGram WPFar WPRow WPPrefix WPIntervals WPBound WPPeak WPScale
cat > "$out/Audit.lean" <<'LEAN'
import WPScale
#print Lumen.KL.wave
#print Lumen.ParentPhases.Span
#check Lumen.ParentPhases.pair
#print axioms Lumen.ParentPhases.pair
#print Lumen.WeightedParents.Data
LEAN
awk '$1=="def" {print "#print Lumen.WeightedParents."$2}
     $1=="theorem" {print "#check Lumen.WeightedParents."$2; print "#print axioms Lumen.WeightedParents."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
