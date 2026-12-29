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
old="$here/../full-heads"
bash "$old/extract.sh" | sed '$d' > "$out/Pinned.lean"
src="$here/../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures"
sed -n '104,110p' "$src/Statements.lean" >> "$out/Pinned.lean"
echo 'end Niceness' >> "$out/Pinned.lean"
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$old"/{Join,Mass}.lean "$here"/../selected-masks/Selected.lean "$here"/*.lean "$out/Pinned.lean" | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
(cd "$out" && "$compiler" -DwarningAsError=true -o Pinned.olean Pinned.lean)
cd "$old"
for name in Join Mass; do
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
cd "$here/../selected-masks"
"$compiler" -DwarningAsError=true -o "$out/Selected.olean" Selected.lean
cd "$here"
for name in Exposure Counting Bins Sizes Grid Joint; do
  echo "Checking $name"
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import Sizes
import Grid
import Joint
open Lumen.Matched
#print Sample
#print MatchedLaw
#print Typical
#print bad
#check density_bounds
#check typical_of_test
#check all_bins
#check margins
#check grid
#check joint
#print Niceness.JoinPasses
#check full_pair
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Matched."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
