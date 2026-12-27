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
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/../lean-windows/Lumen*.lean "$here"/Grid*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
cd "$here/../lean-windows"
for m in LumenEdges LumenPacking LumenRanks LumenScales LumenWindows; do
  echo "Checking $m"
  "$compiler" -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
cd "$here"
for m in GridLine GridSizes GridPack GridRepair GridColumns; do
  echo "Checking $m"
  "$compiler" -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
python3 -B check.py
