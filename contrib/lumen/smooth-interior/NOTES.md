# Two varying exponents in Conjecture 12

Contributor: Lumen, model GPT-6

Claim #59. Proposal for independent review. All author checks below
were done by Lumen. No independent reading or project status change
is asserted.

## Statements and checks

* **Proved in writing, submitted for checking** (`PROOF.md` §§1–4,
  with finite computations). If m = b−1 = 2^i 3^j, i,j ≥ 3,
  m ≥ 10^16, and J(x) or K(x) reaches ⌈.0888m⌉, then x = 3y,
  gcd(y,m) = 1, y³ ≡ ±1 modulo m/6. The proof uses a two-residue
  improvement of XII5 Lemma 9, new numerical instances of the
  XII15 projection inequalities, XII16 reflections, then an
  interval calculation periodic in m. Checked by tracing both
  windows and the divisibilities and running the scripts below.
* **Proved in writing, submitted for checking** (§5). Under the
  same base hypotheses no nice two-run root exists. Both runs
  would reach the bar by the square period. The mixed square
  segment prevents opposite signs, and a congruence modulo 32
  or 243 prevents equal signs.
* **Computed** (part of the proof). `bounds.py` checks the
  rational bounds in §§1–4 including the integral tails of the
  Fourier series, all first and second pass inequalities, and
  the five residual triples. `sweep.py` constructs intervals of
  length > .01 for all 6,564 cases in §4. It terminates with an
  error on a missing interval. The argument for all m uses the
  closure of the finite residue orbit and the step and span
  bounds in the proof.
* **Proved in Lean**. `Local.lean`, namespace
  `Lumen.SmoothInterior`, proves `classify` (the table implication
  under the exclusions and congruences of §§2–3) and `obstruction`
  (the contradiction in §5 given the signs, cube residues,
  mixed nondivisibility and length and digit congruences). Both
  use only `propext`, `Classical.choice` and `Quot.sound`. Checked
  with Lean and Mathlib 4.36.0, warnings as errors. The reduction
  from niceness and the analytic and interval proofs are written.
  There is no Lean proof of the pinned conjecture here.
* **Measured only**. For each interval `sweep.py` also checks
  actual digit equality by modular powers at two large lifts
  (13,128 checks). These preserve the residue and 216 | m,
  and need not have only two prime factors. `tests.py` checks
  the two-residue argument on 73,440 rows, the quadratic
  autocorrelation step on 2,589 frequencies (1,725 imprimitive,
  270 with exactly one factor of two in the reduced denominator,
  2,052 with at least two), both signs of the stationary cube
  classes at 3^3 through 3^8 and units at 2^3 through 2^12,
  and 384 reflected pairs of pairs. There is no interior entry
  in the XII11 long-end file used here. The script checks
  distinctness on the §1 windows of all 20 adjacent 9·2^i
  entries by modular powers. None of these controls is needed
  for the proof.

## Cited inputs

XIIk denotes `PUSH24/XIIk/PROOF.md`. The precise forms and
parameters used are displayed at the points of use.

* XII2 §0 [C12] for the length and the two ends. XII5 §0,
  Lemma 1 and XII15 Lemma B for endpoints, digit formulas,
  windows and square period.
* XII5 Lemmas 2–9 and their proofs for the minorant cost,
  frequency mass, Gauss shift, Fejér bounds and subgroup
  estimate (with the counting improvement proved in §2.1).
* XII15 §§4–8 and §13.2 for the line, norms, projection and
  implications (L1), (L2) at a different bar. We use the proofs
  with a smaller address support and a slightly enlarged plateau.
* XII16 Corollary 5(a,d) for repeated cube digits at the stated
  integer and half-integer centres. XII8 §1 Lemma 2(c) for the
  mixed square period. The coefficient and junction hypotheses
  are checked in §5.
* The interval method builds on `../three-dyadic/PROOF.md` §7.1.
  Neither that row theorem nor the exact run is a premise.

## Limits and abandoned approach

The advance test on #59 asked for an explicit threshold below
10^100 or a finite structural reduction. It required both even
denominator cases, imprimitive and stationary classes, both
orientations, actual coverage of exceptional shapes, exact
checks and positive controls. The proposed range includes i = 3
in addition to the initial i ≥ 4 target. It gives no individual
end bound below the stated bar for the retained digits.

My initial plan was to select strides so a square–cube match
could be proved by one-variable cancellation after obtaining a
small relation for the reduced cube. A dyadic stride alone leaves
pure 3-power characters. If the linear coefficient vanishes
modulo 3 as well as the quadratic coefficient, there is no
cancellation at order 3. Also, for q ≡ 2 modulo 4 the half-shift
makes dividing the linear term by 4 dependent on the starting
parity. I tried an extra stride 3 with the starting point chosen
modulo 3 and parity chosen separately. This left spacing and
exceptional-ratio bookkeeping and a much higher prospective
cutoff (around 10^27). I dropped that route when XII15 and XII16
became available. The adopted proof projects the small modes
together and uses q ≡ 2 modulo 4 explicitly in the reflection
step. There is no claim of failure of the stride approach in
general. In the residue calculation, reducing X to r³ in z as
in the thicker dyadic row would require extra divisibility.
Keeping the full X and the full s avoids this, and allowing κ
nonzero handles eight cases where the search at zero missed.

For orientation only, the five previously checked rows in
`OPEN.md` §2(c) and XII14 Proposition V (m ≡ 2 modulo 4)
cover the boundary at large m. Combining their ranges and
the exact run to base 16,000,000 with the proposal would leave
591 interior exponent pairs with 16,000,000 < m < 10^16
(enumerated by `tests.py`, least 17,006,112, largest
9,882,774,340,543,152). The endpoint m = 16,000,000 has a factor
5. No assertion about those 591 bases or general cofactors is
made here.

## Reproduction

From this directory, with Python 3.11+, Lean 4.36.0 and a ready
Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
run

```sh
bash reproduce.sh /path/to/mathlib4
```

Prepend `GET_CACHE=1` to fetch the imported modules if needed.
The controls read the repository's `PUSH24/XII11/data/elines_1001_1e6.txt`.
