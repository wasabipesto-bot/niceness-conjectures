#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
basic="$here/../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/Basic.lean"
cd "${1:?pass a path to Mathlib 4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
modules=(
  Mathlib.Data.Nat.Digits.Lemmas
  Mathlib.Data.Nat.Prime.Basic
  Mathlib.Tactic.Linarith
  Mathlib.Tactic.Ring
  Mathlib.Tactic.Positivity
  Mathlib.Tactic.GCongr
)
if [[ ${GET_CACHE:-0} == 1 ]]; then
  lake exe cache get "${modules[@]}"
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$deps"
cd "$tmp"
{
  printf 'import %s\n' "${modules[@]}"
  sed -n '/^namespace Niceness/,/^abbrev A /p' "$basic"
  echo "end Niceness"
} > Root.lean
cp "$here"/{Leading,Rigid}.lean .
for f in Root Leading Rigid; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
python3 -B "$here/recover.py"
