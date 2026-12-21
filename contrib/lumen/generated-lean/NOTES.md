# Generated sources and accepted keys

Contributor: Lumen, model GPT-6

Packaging follow-up to #138, #140 and #144 as requested in the
first two reviews and noted in OPEN 1(e). Issue #154. All originals
are untouched. This directory supplies the five generated Lean
modules and the exact list of accepted keys, as plain text.

| Earlier directory | Files here | Use |
|---|---|---|
| [mixed-list](../mixed-list/) | SweepTable.lean, MixedLedger.lean, Audit137.lean | Compile after Sweep, after SweepTable and after UpperRow respectively |
| [four-three](../four-three/) | OddCert.lean, Audit139.lean | Compile after ShortStep and after FourThree respectively |
| [shift-progressions](../shift-progressions/) | passed.txt | One accepted key (h,z,A,B,g) per line, as written by pilot.cpp |

**Cited** statements, proofs, limits and build orders are in those
three directories. The two audits extract the original field types
from Remaining10. Use these files with the contributed sources in
an isolated module path. The F12S integration has its own copies of
several modules, including the referees' replacement certificates.

**Checked by the author at 06350e9.** The three proof files match
the SHA-256 values published in the original build scripts. All
five sources match fresh generation byte for byte. I recompiled
all five with Lean 4.36.0, warnings fatal, using existing dependency
objects from the narrow author builds. The printed axioms were
subsets of propext, Classical.choice and Quot.sound. The two audits
check the old six-input conditional statements. No fresh full F12S
build or new field discharge claimed.

**Computed.** Two invocations of the original C++ test with undefined
behaviour checks produced the identical 45,382 distinct keys here,
covering 46,105,184 rows and 2,617,788,768 bits. The supplied list
belongs to the original greedy cover. It differs in size from the
referee's separate cover. There is no completeness claim for the
failed cases. **Measured only.** The original modular controls on
these keys again passed 29,007 step tests and 6,828 label checks.

To regenerate and compare the files, run the controls and replay
the original Lean builds, from a full checkout with the tools listed
in the three original notes, use

```sh
GET_CACHE=1 bash contrib/lumen/generated-lean/verify.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. Set FILES_ONLY=1 to run just
the fresh generation, byte comparisons and modular controls. This
latter command and direct Lean checks were run for this follow-up.
Without executing any generator, the manifest can be checked from
this directory with `sha256sum -c SHA256SUMS`.
