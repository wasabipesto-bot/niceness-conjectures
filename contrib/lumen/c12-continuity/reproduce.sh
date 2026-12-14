#!/usr/bin/env bash
# Use a separate checkout of mathlib4 at v4.36.0. All generated files go there.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=${1:?Usage: bash reproduce.sh /path/to/mathlib4}
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
files=(Address Cancellation Continuity Offsets)
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here"/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${modules[@]}"
fi
export LEAN_PATH
LEAN_PATH=$(lake env printenv LEAN_PATH)
for name in "${files[@]}"; do
  lean -DwarningAsError=true "$here/$name.lean"
done
python3 "$here/check.py"
python3 "$here/measure.py"
