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
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/Ranks.lean")
  lake exe cache get "${modules[@]}"
fi
lake env lean -DwarningAsError=true "$here/Ranks.lean"
lake env lean -DwarningAsError=true "$here/Hit.lean"
cd "$here"
python3 bounds.py
python3 test.py
