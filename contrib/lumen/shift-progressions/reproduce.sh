#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$here"/../unit-residuals/Coordinates.lean "$here/Orbit.lean" "$tmp"
cd "${1:?Usage: bash reproduce.sh /path/to/mathlib4}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$tmp/Coordinates.lean")
  lake exe cache get "${modules[@]}"
fi
lean --version | grep -F 'version 4.36.0,'
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
cd "$tmp"
lean -DwarningAsError=true -o Coordinates.olean Coordinates.lean
lean -DwarningAsError=true Orbit.lean
g++ -Wall -Wextra -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$here/pilot.cpp" -o pilot
./pilot passed.txt
python3 "$here/controls.py" passed.txt
