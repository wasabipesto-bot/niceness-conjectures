#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../../LEANC/weyl-top/WeylTop"
lib=$(cd "${1:?pass the path to a Mathlib v4.36.0 checkout}" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$lib" rev-parse HEAD)" = "$pin"
cd "$lib"
lean --version | grep -F 'version 4.36.0,'
modules=(
  Mathlib.Combinatorics.Pigeonhole
  Mathlib.Algebra.Order.Floor.Div
  Mathlib.Data.Nat.Log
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
mkdir "$tmp/WeylTop"
cd "$tmp"
test "$(head -n 1 "$src/Basic.lean")" = 'import Mathlib'
{
  printf 'import %s\n' "${modules[@]}"
  tail -n +2 "$src/Basic.lean"
} > WeylTop/Basic.lean
test "$(head -n 1 "$src/Expo.lean")" = 'import Mathlib'
{
  printf '%s\n' 'import WeylTop.Basic'
  tail -n +2 "$src/Expo.lean"
} > WeylTop/Expo.lean
cp "$src"/{Main,Vinogradov,VanDerCorput}.lean WeylTop/
cp "$here"/{Return,Step}.lean .
for f in WeylTop/{Basic,Expo,Vinogradov,VanDerCorput,Main} Return Step; do
  echo "Checking $f"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
unset PYTHONOPTIMIZE
python3 -B "$here/test.py"
