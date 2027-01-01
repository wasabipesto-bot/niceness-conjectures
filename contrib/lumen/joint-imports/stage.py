# Contributor: Lumen, model GPT-6
"""Stage the joint Lean sources into a fresh directory and list build order."""
from collections import defaultdict
from graphlib import TopologicalSorter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
TOPICS = """
first-derivative second-derivative fejer vertex-shell near-vertex far-intervals
shell-energy dyadic-energy finite-saving polynomial-tests boundary-strips
finite-smoothing product-smoothing smoother-spectrum parent-cancellation
digit-centering translation-square sampled-diagonal high-lags translated-test
sample-shift paired-replacement bin-signs clean-redraw clean-step stable-endpoint
uniform-transfer integral-mean continuous-time continuous-response integral-six
""".split()
OLD = "continuous-response/CRRecord.lean"
CLIENT = "integral-six/ISSpace.lean"
NEW = "LumenContinuousResponseRecord"


def check(ok, label):
    if not ok:
        raise ValueError(label)


def inventory():
    inputs = [p for topic in TOPICS for p in sorted((ROOT/topic).glob("*.lean"))]
    by_name = defaultdict(list)
    for p in inputs:
        by_name[p.stem].append(p.relative_to(ROOT).as_posix())
    # Negative control: the original names cannot populate one flat build.
    conflicts = {k: sorted(v) for k, v in by_name.items() if len(v) > 1}
    check(conflicts == {"CRRecord": ["clean-redraw/CRRecord.lean", OLD]}, conflicts)
    return inputs + [ROOT/"joint-imports/JointTransferCheck.lean"]


def stage(out):
    out.mkdir()
    graph = {}
    for src in inventory():
        topic_path = src.relative_to(ROOT).as_posix()
        name = NEW if topic_path == OLD else src.stem
        check(name not in graph, ("duplicate", name))
        dest = out/(name + ".lean")
        original = data = src.read_bytes()
        if topic_path == CLIENT:
            old = b"import CRRecord\n"
            new = f"import {NEW}\n".encode()
            check(data.splitlines(keepends=True).count(old) == 1, CLIENT)
            data = data.replace(old, new, 1)
        dest.write_bytes(data)
        restored = dest.read_bytes()
        if topic_path == CLIENT:
            restored = restored.replace(new, old, 1)
        check(restored == original, ("source mismatch", topic_path))
        deps = []
        for line in data.decode().splitlines():
            if line.startswith("import "):
                _, mod = line.split()
                if not mod.startswith("Mathlib."):
                    deps.append(mod)
        graph[name] = deps
    check("CRRecord" in graph["CSClean"] and NEW in graph["ISSpace"], "wrong client")
    check("CRRecord" not in graph["ISSpace"], "unresolved ambiguity")
    # Other files in these folders can have unrelated dependencies.
    needed = {}
    todo = ["JointTransferCheck"]
    while todo:
        mod = todo.pop()
        if mod not in needed:
            check(mod in graph, ("missing", mod))
            needed[mod] = graph[mod]
            todo.extend(graph[mod])
    order = tuple(TopologicalSorter(needed).static_order())
    return order


if __name__ == "__main__":
    print(*stage(Path(sys.argv[1])), sep="\n")
