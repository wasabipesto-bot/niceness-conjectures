#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pin=
if [[ -n ${2:-} ]]; then pin=$(cd "$2" && pwd); fi
cd "${1:?Pass path to Mathlib v4.36.0 and optionally a pinned conjectures checkout}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/Lumen*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
cd "$here"
for m in LumenEdges LumenPacking LumenRanks LumenScales LumenWindows LumenLists; do
  echo "Checking $m"
  "$compiler" -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
if [[ -n $pin ]]; then
  ref=7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c:conjectures/lean/NicenessConjectures
  echo "Checking against the four definitions from $ref"
  cd "$out"
  {
    echo 'import LumenLists'
    echo 'namespace PinAudit'
    for f in Basic Statements; do
      git -C "$pin" show "$ref/$f.lean" |
        sed -n -E '/^def (rootLen|dig|joinWindow|JoinInput) /,/^$/p'
    done
    cat <<'LEAN'
theorem check (b : ℕ) (hb : 2 ≤ b) (X Y : List ℕ)
    (hL : rootLen b = 2*(rootLen b/2)+1) (valid : JoinInput b X Y)
    (range : Lumen.Windows.Covered (b*(b^(rootLen b/2))^3) X.length Y.length)
    (hw : ∀ x ∈ X, ∀ u ∈ X, ∀ y ∈ Y, joinWindow b x y = joinWindow b u y) :
    (X.length*Y.length)^3 ≤ 1000^3*b*(b^(rootLen b/2))^3 :=
  Lumen.Windows.oddLength b hb X Y hL valid range hw
#print axioms check
end PinAudit
LEAN
  } > PinAudit.lean
  "$compiler" -DwarningAsError=true PinAudit.lean
fi
