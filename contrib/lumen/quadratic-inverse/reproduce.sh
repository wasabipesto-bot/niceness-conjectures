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
cp "$src/VanDerCorput.lean" WeylTop/
for file in WeylTop/Basic WeylTop/VanDerCorput Spacing Leading Prefix Inverse; do
  case "$file" in
    WeylTop/*) ;;
    *) cp "$here/$file.lean" . ;;
  esac
  echo "Checking $file"
  lean -DwarningAsError=true -o "$file.olean" "$file.lean"
done
