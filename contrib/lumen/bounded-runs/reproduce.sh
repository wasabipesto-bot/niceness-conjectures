#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lib=${1:?Usage: bash reproduce.sh /path/to/mathlib4}
cd "$lib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 'version 4.36.0,'
base="$here/../c12-continuity"
if [[ "${GET_CACHE:-0}" = 1 ]]; then
  mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$here/Projection.lean" "$base/Continuity.lean" | LC_ALL=C sort -u)
  lake exe cache get "${modules[@]}"
fi
export LEAN_PATH
LEAN_PATH=$(lake env printenv LEAN_PATH)
python3 - "$here" "$base" <<'PY'
import os, shutil, subprocess, sys, tempfile
from pathlib import Path
with tempfile.TemporaryDirectory() as tmp:
    for source in (Path(sys.argv[2]) / "Continuity.lean", Path(sys.argv[1]) / "Projection.lean"):
        shutil.copy(source, tmp)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", source.stem+".olean", source.name],
                       cwd=tmp, env=dict(os.environ, LEAN_PATH=tmp+os.pathsep+os.environ["LEAN_PATH"]), check=True)
PY
python3 "$here/check.py"
