"""Build in a temporary directory. Compare exact outputs and replay the search."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

here = Path(__file__).resolve().parent


def call(*args):
    return run(args, cwd=here, stdout=-1, check=True, text=True).stdout


with TemporaryDirectory() as tmp:
    build = Path(tmp)
    cxx = ("g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror")
    call(*cxx, "exact.cpp", "-lgmpxx", "-lgmp", "-o", build / "exact")
    cpp = call(build / "exact")
    print("k n%1000000007 n%1000000009 square_length cube_length distinct")
    print(cpp, end="", flush=True)
    call("lean", "-DwarningAsError=true", "-c", build / "Replay.c", "Replay.lean")
    call("leanc", "-O3", build / "Replay.c", "-o", build / "lean-replay")
    lean = call(build / "lean-replay")
    if cpp != lean or len(cpp.splitlines()) != 6:
        sys.exit(f"check Lean output\n{lean}")
    print("Lean matches GMP", flush=True)
    call(*cxx, "scan.cpp", "-o", build / "scan")
    rows = call(build / "scan", *sys.argv[1:]).splitlines()
    print("Heuristic search lines matching the witness parameters")
    cases = set()
    for line in (here / "exact.cpp").read_text().splitlines():
        if line.startswith("    {") and line[5].isdigit():
            cases.add(tuple(map(int, line.strip(" {},").split(",")[:-1])))
    if len(cases) != 6:
        sys.exit("missing table entries")
    for line in rows:
        key = tuple(map(int, line.split()[1:10]))
        if key in cases:
            print(line)
            cases.remove(key)
    if cases:
        sys.exit(f"inputs absent from search output: {cases}")
