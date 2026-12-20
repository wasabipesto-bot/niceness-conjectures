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
    grep '^def t0 ' "$src/F12S/Defs.lean"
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
# Prefer the exact PR inputs. If the local checkout lacks an object, fetch it
# in a separate temporary repository. The caller's refs remain unchanged.
copy_input() {
  local rev=$1 path=$2
  if git -C "$root" cat-file -e "$rev:$path" 2>/dev/null; then
    git -C "$root" show "$rev:$path" > "${path##*/}"
  elif [[ -f $root/$path ]]; then
    cp "$root/$path" .
  else
    if [[ ! -d inputs ]]; then git init -q inputs; fi
    if ! git -C inputs cat-file -e "$rev:$path" 2>/dev/null; then
      git -C inputs fetch -q --depth=1 https://github.com/wasabipesto-bot/niceness-conjectures.git "$rev"
    fi
    git -C inputs show "$rev:$path" > "${path##*/}"
  fi
}
for name in Address Labels Windows Arc; do
  copy_input 930e4acd51e14a4d3de542c72fd137da980dfcb0 "contrib/lumen/square-address/$name.lean"
done
copy_input 439fed6839a606b0ee1c1e9ccd7d2f2199f19733 contrib/lumen/off-line/Denominator.lean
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
cp "$root/LEANC/weyl-top/WeylTop/VanDerCorput.lean" WeylTop/
cp "$root/contrib/lumen/fejer-all"/*.lean "$here"/*.lean .
{
  echo 'import Exclusion'
  echo 'namespace F12S'
  echo 'structure Target129 : Prop where'
  grep -A1 '^  c12_65a : ∀' "$src/F12S/Remaining6.lean"
  echo 'theorem field_check : Target129 := ⟨Lumen.FiniteSquare.c12_65a⟩'
  echo '#print axioms field_check'
  echo 'end F12S'
} > Audit129.lean
for name in WeylTop/Basic WeylTop/VanDerCorput F12/Expsum Residues Quadratic Tent LemmaC \
  Denominator Address Labels Windows Arc Block Kernel Physical Tail Cost Pairing Zero Upper \
  Compare Grid Exclusion Audit129; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
python3 "$here/check.py"
