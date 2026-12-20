#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=$(cd "${1:?pass the path to Mathlib v4.36.0}" && pwd)
python3 -I "$here/check.py"
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
if [[ ${GET_CACHE:-0} == 1 ]]; then
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds \
    Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr Mathlib.Tactic.FieldSimp
fi
lake env lean -DwarningAsError=true "$here/Relative.lean"
