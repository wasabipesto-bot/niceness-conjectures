#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
basic="$here/../../../F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/Basic.lean"
cd "${1:?Pass the path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/../tail-tree/Tree.lean" "$here/Permanent.lean" "$here/Transfer.lean")
  lake exe cache get Mathlib.Data.Finset.Sort "${modules[@]}"
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
cd "$tmp"
mkdir NicenessConjectures
# One documentation change from the mirror to the pinned input.
sed 's|^/-- I_b: roots whose square and cube .*|/-- I_b: roots of the square-and-cube problem with the right total length. -/|' "$basic" > Pinned.lean
echo "eca15a0452eef7551187cafa4e4f8d83231fec359d938aaa18e36f0ab5883a32  Pinned.lean" | sha256sum -c -
{
  echo 'import Mathlib.Data.Finset.Sort'
  echo 'import Mathlib.Data.Nat.Digits.Lemmas'
  echo 'import Mathlib.Data.Nat.Prime.Basic'
  sed '/^import Mathlib$/d' Pinned.lean
} > NicenessConjectures/Basic.lean
cp "$here/../tail-tree/Tree.lean" "$here/Permanent.lean" "$here/Transfer.lean" .
for f in NicenessConjectures/Basic Tree Permanent Transfer; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
python3 -B "$here/check.py"
