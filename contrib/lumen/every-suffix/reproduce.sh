#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass path to Mathlib v4.36.0}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
compiler="$(lean --print-prefix)/bin/lean"
unset LEAN_PATH
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
bash "$here/../full-heads/extract.sh" > "$out/Pinned.lean"
if [[ ${GET_CACHE:-0} == 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean "$here"/../deep-window/*.lean "$out/Pinned.lean" | sort -u)
  lake exe cache get "${modules[@]}"
fi
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$path"
(cd "$out" && "$compiler" -DwarningAsError=true -o Pinned.olean Pinned.lean)
cd "$here/../deep-window"
for name in DeepReadout DeepSweep DeepZones DeepFit DeepCount DeepStages DeepTrial; do
  echo "Checking $name"
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
cd "$here"
for name in EverySuffix AllChoices; do
  echo "Checking $name"
  "$compiler" -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
cat > "$out/Audit.lean" <<'LEAN'
import AllChoices
open Lumen.Every
#print Niceness.joinWindow
#print Lumen.Deep.passes
#print Lumen.Deep.Bins
#print lowerOK
#print works
#print choices
#check per_value
#check count
#check necessary
#check exact_choices
LEAN
awk '$1=="theorem" {print "#print axioms Lumen.Every."$2}' "$here"/*.lean >> "$out/Audit.lean"
(cd "$out" && "$compiler" -DwarningAsError=true Audit.lean)
python3 -B check.py
