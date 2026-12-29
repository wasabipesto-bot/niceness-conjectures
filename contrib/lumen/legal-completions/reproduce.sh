#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  sources=("$here"/../narrow-words/*.lean "$here"/*.lean "$here"/../offset-words/Lifts.lean)
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "${sources[@]}" | sort -u)
  lake exe cache get "${modules[@]}"
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
cd "$here/../offset-words"
"$compiler" -DwarningAsError=true -o "$out/Lifts.olean" Lifts.lean
check_modules() {
  for name in "$@"; do
    echo "Checking $name"
    "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  done
}
cd "$here/../narrow-words"
check_modules Classes Packing Estimates Tests Loss Completion
cd "$here"
check_modules LastLetter PackingPair PairBounds
cat > "$out/Audit.lean" <<'LEAN'
import PairBounds
open Lumen.Completions
#print event
#print Bins
#print pairs
#check count_pairs
#check sandwich
#check full_hit
#check other_slot
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Completions."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
