#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
energy=${2:-"$here/../line-energy"}
if [[ -d "$energy" ]]; then
  energy=$(cd "$energy" && pwd)
elif (( $# > 1 )); then
  echo "Second argument must be the line-energy directory" >&2
  exit 1
else
  energy=
fi
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$here"/*.lean)
  if [[ -n "$energy" ]]; then
    sources+=("$energy"/*.lean "$here"/../offset-words/{Lifts,Lines}.lean)
  fi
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
cd "$here"
check_modules Split Rows Weights Letters Transfer Offsets
cat > "$out/Audit.lean" <<'LEAN'
import Offsets
open Lumen.Bins
#print weight
#print score
#print paired
#print Tests
#check separate
#check fixedSet
#print axioms separate
#print axioms transfer
#print axioms fixedSet
LEAN
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
if [[ -n "$energy" ]]; then
  cd "$here/../offset-words"
  check_modules Lifts Lines
  cd "$energy"
  check_modules Energy Directions Compare Starts Projection Larger Boxes Reindex Joint Cost Bound Ranges Original
  cd "$here"
  check_modules Bridge
  cat > "$out/Combined.lean" <<'LEAN'
import Bridge
open Lumen.Bins
#print delta
#check weighted400
#check weighted4000
#check weightedA
#check absorb
#print axioms weighted400
#print axioms weighted4000
#print axioms weightedA
#print axioms absorb
LEAN
  (cd "$out" && "$compiler" -DwarningAsError=true Combined.lean)
else
  echo "Standalone check only. Supply the line-energy directory for Bridge.lean."
fi
python3 -B check.py
