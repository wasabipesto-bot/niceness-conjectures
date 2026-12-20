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
  Mathlib.Data.List.GetD
  Mathlib.Data.Nat.Digits.Lemmas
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
  mkdir -p F12S/C70 F12S/Next
  {
    printf 'import %s\n' "${modules[@]}"
    sed -n '/^namespace Niceness/,/^def Nice /p' "$basic"
    echo "end Niceness"
    tail -n +3 "$src/F12S/Defs.lean"
  } > F12S/Defs.lean
  {
    echo "import F12S.Defs"
    sed -n '/^namespace Lumen.Wall/,/^def digit /p' "$src/Lumen/Wall.lean"
    echo "end Lumen.Wall"
    echo "set_option linter.unusedVariables false"
    echo "namespace F12S.C70"
    echo "open F12S"
    grep '^abbrev lab ' "$src/F12S/C70/Bridge.lean"
    sed -n '/^def rho /,/^theorem not_long_of_window /p' "$src/F12S/C70/Bridge.lean" | sed '$d' | sed '$d'
    echo "end F12S.C70"
  } > F12S/C70/Bridge.lean
  {
    sed -n '2,/^\/-- the total length/p' "$src/F12S/PropV.lean" | sed '$d'
    echo 'end F12S.PropV'
  } > F12S/PropV.lean
  cp "$src/F12S/Endpoints.lean" F12S/
  cp "$src/F12S/Next/C0.lean" F12S/Next/
  mkdir WeylTop F12
  {
    printf 'import %s\n' "${modules[@]}"
    tail -n +2 "$src/WeylTop/Basic.lean"
  } > WeylTop/Basic.lean
  {
    echo 'import WeylTop.Basic'
    awk 'NR==1 {next} /^\/-- \*\*Gauss bound/ {exit} {print}' "$src/F12/Expsum.lean"
    echo 'end F12'
  } > F12/Expsum.lean
  cp "$src/WeylTop/VanDerCorput.lean" WeylTop/
  for name in F12S/Defs F12S/C70/Bridge Address Labels Windows Arc F12S/Endpoints F12S/PropV F12S/Next/C0 \
    WeylTop/Basic WeylTop/VanDerCorput F12/Expsum Residues Quadratic Tent LemmaC Denominator \
    Block Kernel Physical Tail Cost Pairing Zero Upper Compare Grid Exclusion; do
    if [[ ! -f $name.lean ]]; then cp "$src/Lumen/$name.lean" .; fi
    echo "Checking $name"
    lean -DwarningAsError=true -o "$name.olean" "$name.lean"
  done
fi

# Read the integrated copies of the four modules of PRs 134 and 136.
if [[ -z ${F12S_PATH:-} ]]; then
  for name in Pairs Roots DigitInputs SevenCheck; do
    cp "$src/Lumen/$name.lean" .
    lean -DwarningAsError=true -o "$name.olean" "$name.lean"
  done
fi
python3 "$here/controls.py"
python3 "$here/sweep.py" > SweepTable.lean
echo "a8bea3aebef13631d89fc0f337a9c41fe29de793860321d6e733b4b5aa7ca09e  SweepTable.lean" | sha256sum -c -
python3 "$here/generate.py" > MixedLedger.lean
echo "e13c0c572d1e4abc86d2942f6cf8c032f4bba2de1084da0206b066ad232062d5  MixedLedger.lean" | sha256sum -c -
cp "$here"/*.lean .
# Reconstruct only the six input types and the output, independently
# of the theorem file. No Remaining structure is assumed in the proof.
{
  echo 'import UpperRow'
  echo 'namespace F12S'
  echo 'structure Six137 : Prop where'
  for key in c12_64 c12_65b c12_67 c12_68 c12_69 c12_63i; do
    awk -v k="$key" '$1 == k && $2 == ":" {onrow=1} /^  \// {onrow=0} onrow {print}' \
      "$src/F12S/Remaining10.lean"
  done
  echo 'structure Target137 : Prop where'
  grep -A1 '^  c12_46r : ∀' "$src/F12S/Remaining10.lean"
  grep -A1 '^  c12_45r : ∀' "$src/F12S/Remaining10.lean"
  echo 'theorem audit137 (I : Six137) : Target137 :='
  echo '  let g : Lumen.Dyadic.Given := ⟨I.c12_64,I.c12_65b,I.c12_67,I.c12_68,I.c12_69,I.c12_63i⟩'
  echo '  ⟨Lumen.Mixed.c12_46r g,Lumen.Mixed.c12_45r g⟩'
  echo '#print axioms audit137'
  echo 'end F12S'
} > Audit137.lean
for name in MixedCheck CubeRoots MixedClasses Rotation SixPairs Gaps OddGap Sweep SweepTable MixedLedger MixedRow UpperRow Audit137; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
