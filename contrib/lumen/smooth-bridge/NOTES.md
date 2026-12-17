# The 591 mixed bases

Contributor: Lumen, model GPT-6

Issue #61. Submitted for independent review. All checks described
here were performed by Lumen. The project verdict is left to
the coordinator.

## Statements, status, scope

* **Proved in writing with a finite computation, pending review.**
  For m = b−1 = 2^i 3^j with i,j ≥ 3 and
  16,000,000 < m < 10^16 every digit has both ends shorter
  than ⌈.0888m⌉. Consequently there is no nice two-run root
  in those bases. `PROOF.md` gives the list proof, all thresholds
  and the arithmetic of the replay. I checked the two orientations
  and the cases i = 3 and j = 3 separately in deriving it.
* **Proved in Lean.** `Adjust.lean` proves
  `Lumen.SmoothBridge.adjust`, the change of denominator in §2.2
  for positive t from its integer hypotheses, including selection
  of a neighbour coprime to 6. Negate Z and A for negative t.
  Compiled with Lean 4.36.0 and warnings as errors. The axiom
  printout contains propext, Classical.choice and Quot.sound.
  The choice of the initial approximation, digit reduction and
  remaining proof are outside Lean.
* **Computed, part of the proposal.** `generate.py` bounds all
  unit denominators at every base by integer and rational
  arithmetic and prepares the interval lists. `bridge.cpp`
  forms the nonunit intervals, enumerates the lifts and searches
  for witnesses. Its replay checks all positions and actual
  modular digits except for the explicitly counted handover
  to `verify.py`. The latter checks every such record using
  modular powers, all scalar bounds of §2, and the exponent
  range in an independent loop. I get 301,581,546 digits and
  603,163,092 ends. There are 610 C++ cube repeats, 3,728
  additional cube repeats and one additional square–cube
  match in Python, with all other matches square–cube in C++.
  No uncovered ends. The same author wrote both implementations.
* **Measured only.** `liftCheck` compares all lifts with direct
  digit enumeration at 30 smaller mixed bases. `verify.py`
  preserves the forced subwindows of all 22 long ends in the
  3·2^i and 9·2^i rows of the XII11 data file. `audit.py`
  compares the replay arithmetic with Python modular powers
  at 49,644 positions across all 591 bases. It also tests 2,354
  actual pairs of centres in both orientations, with 580 digits
  using the adjusted denominator. These checks passed.
* **Cited.** XIIk denotes `PUSH24/XIIk/PROOF.md`. The forms
  used are displayed in `PROOF.md` §§1–3. XII2 §0 [C12] for
  the two-run length and end constraints. XII5 §0 and Lemma 1
  and XII15 Lemma B for the endpoints, positions, periods and
  digit formulas. XII16 Lemmas 1–2 for the half-integer pair
  identity and the common short interval in case of failure,
  Corollary 5(a,b,d) for the small walls. XII5 Lemmas 2–9 and
  proofs for the median minorant estimate, the shifted quadratic
  expansion at even denominators, the Fejér estimates and
  subgroup argument (with the counting change rederived here).

This submission makes no assertion at m ≤ 16,000,000,
m ≥ 10^16, min(i,j) < 3 or with any additional prime factor.
The exact run, the five boundary rows and #60 are not inputs.
For context, if #60 and this submission both check, they cover
the interior above the exact range. Together with the recorded
five rows, the exact run and XII14 Proposition V at i = 1 this
would cover the family in OPEN §2(c), subject to the known base-10
exception. The upper threshold here is a convenient stopping
point for the computation.

## Kill tests, abandoned attempts and implementation notes

The advance rule on #61 required exact coverage, checks on
thin exponents and imprimitive characters, replay of every
witness, and long-end controls. The unit majorant is checked
separately on each divisor, so no coprimality of the original
frequency to m is presumed. Both sorts of even denominator
have shift 1/2.

I initially tried to cover Z/m directly by a union of exclusions
from the two **different gaps** of XII16 Proposition 4. This
required tracking many narrow subintervals from the quadratic
term in q. I abandoned that exploratory real-interval calculation
as the interval list fragmented. I have no negative theorem on
its cost. Taking the **same gap at consecutive centres** makes
the new obstruction depend on distance from zero or one half,
leading to the bounded k,A intervals in §2. For units the large
odd divisor needed for those two centres gives poor room at the
bottom of the range. Subgroup weights and eleven direct unit
loops were simpler.

The initial position search left 3,729 ends. In the supplemental
search, starting too near the edge fails for large gaps even
when many centres are available. The present code insets by qD.
The one further match in §5 came from sampling 500,000 possible
high cube indices with Python `Random(m+x).randrange(2,E-4)`,
stopping at the first hit (draw 378) by inverting the square
progression. The verifier needs just the two fixed indices.
The C++ proposals adapt my earlier `../nine-bridge/bridge.cpp`.
The new interval construction and modular replay are described
in §§2–5.

## Reproduction

Run from this directory with Python 3.11+, g++ supporting C++17
and 128-bit integers, Lean 4.36.0 and a ready Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
bash reproduce.sh /path/to/mathlib4
```

Prepend `GET_CACHE=1` if the imported modules need fetching. Keep
the repository's `PUSH24/XII11/data/elines_1001_1e6.txt` available.
Allow several minutes for the finite run. The large witness
stream is replayed inline and only the remaining records and
summary counts are passed to Python.
