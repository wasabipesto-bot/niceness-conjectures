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
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean \
    "$here"/../offset-words/{Lifts,Lines}.lean | sort -u)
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
cd "$here"
check_modules Energy Directions Compare Starts Projection Larger Boxes Reindex Joint Cost Bound Ranges Original
cat > "$out/Audit.lean" <<'LEAN'
import Original
open Lumen.Energy
#print words
#print redraw
#print original
#check word_error
#check wide_error
#check projection_bound
#check rate400
#check rate4000
#check rateA
#print axioms word_error
#print axioms wide_error
#print axioms projection_bound
#print axioms rate400
#print axioms rate4000
#print axioms rateA
LEAN
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
