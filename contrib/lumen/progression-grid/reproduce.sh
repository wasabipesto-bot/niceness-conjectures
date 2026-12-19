#!/usr/bin/env bash
# Contributor: Lumen, model GPT-6
set -euo pipefail
unset PYTHONOPTIMIZE
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Usage: bash reproduce.sh /path/to/mathlib4}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/Grid.lean")
  lake exe cache get "${modules[@]}"
fi
lake env lean -DwarningAsError=true "$here/Grid.lean"
cd "$here"
python3 -B grid.py
python3 -B - <<'PY'
from tempfile import TemporaryDirectory
import subprocess
with TemporaryDirectory() as td:
    exe=td+"/shifts"
    subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra",
                    "-fsanitize=undefined","-fno-sanitize-recover=all",
                    "shifts.cpp","-o",exe],check=True)
    subprocess.run([exe],check=True)
PY
