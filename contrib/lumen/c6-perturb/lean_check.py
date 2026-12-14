"""Build the proof and compare with the pinned definitions using narrow imports.

Arguments are the pinned Mathlib checkout and a nice_numbers_research clone
containing the pinned commit. No changes are made to either source tree.
"""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
lib, conjectures = map(Path.absolute, map(Path, sys.argv[1:]))
pin = "7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c"
if sp.check_output(["git", "rev-parse", "HEAD"], cwd=lib).strip() != (
        b"fc4f59e577feb1a4956671bc04ac18aaaf8cd842"):
    sys.exit("wrong Mathlib commit")
if b"version 4.36.0," not in sp.check_output(["lean", "--version"], cwd=lib):
    sys.exit("wrong Lean version")


def pinned(name, sha):
    source = f"{pin}:conjectures/lean/NicenessConjectures/{name}.lean"
    raw = sp.check_output(["git", "show", source], cwd=conjectures)
    if hashlib.sha256(raw).hexdigest() != sha:
        sys.exit(f"wrong source file {name}")
    return raw.decode()


basic = pinned("Basic", "eca15a0452eef7551187cafa4e4f8d83231fec359d938aaa18e36f0ab5883a32")
stmt = pinned("Statements", "4cea6a1ad196012531dd6b1da1ecebf8c32a24a2228522c93d0a813f96b08646")
print(stmt[stmt.index("def conj6constructive"):stmt.index("/-! ### 7.")], flush=True)
imports = """import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort
"""
if basic.count("import Mathlib\n") != 1:
    sys.exit("unexpected import")
if os.environ.get("GET_CACHE") == "1":
    sp.run(["lake", "exe", "cache", "get",
            *[line.split()[1] for line in imports.splitlines()]], cwd=lib, check=True)
path = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=lib, text=True).strip()
with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    (tmp / "NicenessConjectures").mkdir()
    (tmp / "NicenessConjectures/Basic.lean").write_text(basic.replace("import Mathlib\n", imports))
    for name in ["Witness.lean", "AtPin.lean"]:
        shutil.copy(here / name, tmp)
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + path)
    for name in ["NicenessConjectures/Basic", "Witness", "AtPin"]:
        sp.run(["lean", "-s", "65536", "-DwarningAsError=true", "-o",
                f"{name}.olean", f"{name}.lean"], env=env, cwd=tmp, check=True)
