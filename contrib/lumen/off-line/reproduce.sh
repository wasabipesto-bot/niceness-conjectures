#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "${2:-$here/../fejer-all}" && pwd)
root=$(cd "$here/../../.." && pwd)
lib=$(cd "${1:?pass the path to Mathlib v4.36.0}" && pwd)
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
modules=(
  Mathlib.NumberTheory.DiophantineApproximation.Basic
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
  Mathlib.Tactic.FieldSimp
  Mathlib.Tactic.Linarith
  Mathlib.Tactic.GCongr
  Mathlib.Tactic.Ring
  Mathlib.Tactic.LinearCombination
  Mathlib.Tactic.Positivity
)
if [[ ${GET_CACHE:-0} == 1 ]]; then
  lake exe cache get "${modules[@]}"
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$deps"
cd "$tmp"
mkdir WeylTop F12
basic="$root/LEANC/weyl-top/WeylTop/Basic.lean"
expfile="$root/F12/conj12p/F12/Expsum.lean"
test "$(head -n1 "$basic")" = "import Mathlib"
test "$(head -n1 "$expfile")" = "import F12.Forms"
{
  printf 'import %s\n' "${modules[@]}"
  tail -n +2 "$basic"
} > WeylTop/Basic.lean
{
  echo 'import WeylTop.Basic'
  awk 'NR==1 {next} /^\/-- \*\*Gauss bound/ {exit} {print}' "$expfile"
  echo 'end F12'
} > F12/Expsum.lean
cp "$src"/*.lean "$here"/*.lean .
for file in WeylTop/Basic F12/Expsum Residues Quadratic Tent LemmaC Denominator Line Corollary; do
  echo "Checking $file"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
done
