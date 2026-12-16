#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=${1:?Usage: bash reproduce.sh /path/to/mathlib4}
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
files=("$here/Centres.lean" "$here/Local.lean")
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "${files[@]}" | LC_ALL=C sort -u)
  lake exe cache get "${modules[@]}"
fi
export LEAN_PATH
LEAN_PATH=$(lake env printenv LEAN_PATH)
for file in "${files[@]}"; do
  lean -DwarningAsError=true "$file"
done
python3 "$here/bounds.py"
python3 "$here/sweep.py"
python3 "$here/tests.py"
build=$(mktemp -d)
trap 'rm -f "$build/bridge"; rmdir "$build"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra "$here/bridge.cpp" -o "$build/bridge"
"$build/bridge" | python3 "$here/verify.py"
