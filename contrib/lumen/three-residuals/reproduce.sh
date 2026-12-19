#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
lib=$(cd "${1:?Usage: bash reproduce.sh /path/to/mathlib4}" && pwd)
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/../heavy-nine/Nine.lean" "$here/../two-pair/Wall.lean" | sort -u)
  lake exe cache get "${modules[@]}"
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
compile_module() {
  local dir=$1 name=$2
  lean -DwarningAsError=true -R "$dir" -o "$tmp/$name.olean" "$dir/$name.lean"
}
compile_module "$here/../heavy-nine" Nine
compile_module "$here/../two-pair" Wall
compile_module "$here/../six-classes" Scaled
compile_module "$here/../nine-translates" Translate
compile_module "$here" Integral
compile_module "$here" Small
cd "$here"
python3 -B test.py
