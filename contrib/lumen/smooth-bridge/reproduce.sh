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
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/Adjust.lean")
  lake exe cache get "${modules[@]}"
fi
lake env lean -DwarningAsError=true "$here/Adjust.lean"
cd "$here"
python3 - <<'PY'
import subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    exe=work/'bridge'
    sp.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-UNDEBUG','bridge.cpp','-o',exe],
           check=True)
    with (work/'rows').open('w+') as rows:
        sp.run(['python3','generate.py'],stdout=rows,check=True)
        rows.seek(0)
        with (work/'summary').open('w') as out, (work/'misses').open('w') as misses:
            sp.run([exe],stdin=rows,stdout=out,stderr=misses,check=True)
    sp.run(['python3','verify.py',work/'summary',work/'misses'],check=True)
PY

python3 audit.py
