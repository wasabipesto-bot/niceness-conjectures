#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
lib=$(cd "${1:?pass the path to Mathlib v4.36.0}" && pwd)
src="$root/F12S/conj12s"
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
modules=(
  Mathlib.NumberTheory.DiophantineApproximation.Basic
  Mathlib.Data.List.Intervals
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
if [[ -n ${F12S_PATH:-} ]]; then
  # Optional full build, including paths for Niceness and the Lumen modules.
  export LEAN_PATH="$tmp:$F12S_PATH:$deps"
else
  basic="$root/F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/Basic.lean"
  test "$(grep '^def dig ' "$basic")" = 'def dig (b x i : ℕ) : ℕ := x / b ^ i % b'
  # Extract declarations by name, with their original namespaces and bodies.
  mkdir -p F12S/C70
  {
    printf 'import %s\n' "${modules[@]}"
    echo "namespace Niceness"
    grep '^def dig ' "$basic"
    echo "end Niceness"
    echo "namespace F12S"
    echo "open Niceness"
    sed -n '/^def cdiv /,/^def gN /p' "$src/F12S/Defs.lean"
    echo "end F12S"
  } > F12S/Defs.lean
  {
    echo "import F12S.Defs"
    sed -n '/^namespace Lumen.Wall/,/^def digit /p' "$src/Lumen/Wall.lean"
    echo "end Lumen.Wall"
    echo "set_option linter.unusedVariables false"
    echo "namespace F12S.C70"
    echo "open F12S"
    grep '^abbrev lab ' "$src/F12S/C70/Bridge.lean"
    sed -n '/^def rho /,/^theorem lowOK_inj /p' "$src/F12S/C70/Bridge.lean" | sed '$d' | sed '$d'
    echo "end F12S.C70"
  } > F12S/C70/Bridge.lean
  for name in F12S/Defs F12S/C70/Bridge; do
    lean -DwarningAsError=true -o "$name.olean" "$name.lean"
  done
fi
cp "$here"/*.lean .
for name in Address Labels Windows Arc; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
