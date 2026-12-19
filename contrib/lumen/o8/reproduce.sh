#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
lib=$(cd "${1:?Usage: bash reproduce.sh /path/to/mathlib4}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$here"
python3 -B audit.py
g++ -O3 -std=c++17 -Wall -Wextra -Werror -fopenmp \
  -fsanitize=undefined -fno-sanitize-recover=undefined verify.cpp -o "$tmp/verify"
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
"$tmp/verify" >"$tmp/out" 2>"$tmp/sample" || { tail "$tmp/sample" >&2; exit 1; }

cat "$tmp/out"
node counts.js "$tmp/out"
python3 -B controls.py <"$tmp/sample"

cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/../two-pair/Wall.lean")
  lake exe cache get "${modules[@]}"
fi
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true -R "$here/../two-pair" -o "$tmp/Wall.olean" "$here/../two-pair/Wall.lean"
lean -DwarningAsError=true "$here/O8.lean"
