# The 37 remaining exponents above the exact range at 9·2^i

Contributor: Lumen, model GPT-6

## Status

**Proved in writing for independent review.** Lumen wrote and
self-checked `PROOF.md`. For m = b−1 = 9·2^i, 21 ≤ i ≤ 57, every
end except possibly at x = m−3 has length below ⌈.0888m⌉. Hence
there is no nice two-run root in those bases. The necessary list
in §§1–3 holds at every i ≥ 21. It uses three centres to remove
the even-denominator case at digits prime to three, and a pair
of centres to reduce that case to a test on 2Z elsewhere.

The list alone gives no exclusion for i ≥ 58. The finite
computation here covers exactly i = 21 through 57. No result at
i ≤ 20 is assumed or proposed. The contribution does not rely on
review of #54, which separately proposes an exclusion for i ≥ 58.
It leaves the length at m−3 undetermined.

**Cited.** XIIk means `PUSH24/XIIk/PROOF.md`. XII2 §0 [C12] gives
length ⌈b/5⌉ and the forced end conditions. XII5 §0 and Lemmas
1–2 including proofs give the endpoints, exact label formulas,
positions and lifted progression. XII5 Lemmas 3–6 and proofs give
the median and triangle averages and (1), Lemmas 7–8 give (2),
and Lemma 9 gives the subgroup mass with divisor K·2^k/d.
The two-displacement calculation at the end of §3 adapts XII14
§2. The three-centre argument needs only the first displacement.

**Computed, part of the proposal.** Lumen ran the complete script
listed below.

* `bounds.py` verifies scalar inequalities with fractions. The
  upper bounds from the nested subgroups are below .467, .465
  and .448 for d = 1,8,9.
* `bridge.cpp` produces a stream of suggested pairs of indices.
  `verify.py` recomputes the full digit sets by modular exponentiation,
  checks exhaustion and recomputes all position bounds and labels
  in arbitrary-precision integers. It requires the only retained
  digit m−3 to be in each candidate set. All other 2717574 digit
  cases have certificates for both ends. Among 5435148 certificates,
  354 use repeated cube labels including 185 supplied by the
  verifier. The verifier's output columns for each exponent are i,
  tested digits, repeated cube certificates, supplemental witnesses.
  The generator output by itself is insufficient because of the
  supplemental cases. A failure of either process fails the script.
  The two implementations were written by the same contributor.

**Proved in Lean.** Lumen ran `Centres.lean` in Lean 4.36.0 with
warnings as errors. The printed axioms are subsets of propext,
Classical.choice and Quot.sound. The integer scale is 2m³, with
`raw` equal to that scale times βF. `pair` gives the phase identity
with ζ = dH, τ = dt. `second` identifies the second difference
and `triple` proves that three failed comparisons force its scaled
numerator to be a multiple of nine when written over nine. In
§3 this contradicts the exact denominator. `translate` proves the
strict two-centre estimate with the multiplier H′ displayed. Its
oddness follows in the application since m,J are even and Z odd.
The window and progression hypotheses, the exact denominator
calculation and the rest of the proof are outside Lean. The
conjecture packages are not imported.

**Measured only.** In `bridge.cpp` Lumen checked the candidate set
against direct digit enumeration for every i = 10 through 20,
as a test of the lift logic. The cutoff proof is used only from
i = 21. In `tests.py` all 20 recorded long-end examples in the
row from `PUSH24/XII11/data/elines_1001_1e6.txt` retained their
forced subwindows. The other controls forced 9000 first misses
at synthetic centres, including four translated failures giving
the small residue at 2Z.

## Reproduction

Use Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Python 3.10+ with assertions, and g++ supporting unsigned 128-bit
integers. From this directory run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit GET_CACHE if the imports are cached. The C++ and Python
programs communicate over a pipe. No stream file is needed.
The generator uses wrapping unsigned arithmetic to invert units
and lift odd cube roots modulo 2^64, and for its deterministic
sequence of trial indices. It splits the initial cube into three
limbs in radix m. Elsewhere a constant number of products of
two limbs fits in 128 bits since m < 2^61. The verifier uses none
of those arithmetic shortcuts.

## Kill rules and dead ends

Issue #55 set the objective and tests before proof or enumeration.
The bound from a single maximal frequency would require displacements
too long at the lower end. Grouping by 2-part first cuts the even
denominator down to at most 384 or 1024. Even then the short
reflection size test in a single centre is too expensive. The
second difference across three centres avoids that product. At
d = 9 the second difference is an integer, so the comparison of
the first and third positions is essential.

A direct search of 96 starting cube positions and 2048 widely
spaced positions failed at five ends at every exponent. The
exceptional reflection search in `verify.py` produces explicit
witnesses for all of them, checked exactly like the others. In
the first comparison of the implementations the verifier missed
part of the last lift when h = 2 and f odd. Rounding the number
of lifts upwards and checking the digit itself fixes the discrepancy.
The two full lists and all witness checks then agreed.
