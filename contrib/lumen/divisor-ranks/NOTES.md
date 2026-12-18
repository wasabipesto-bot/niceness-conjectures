# Lower cutoff via the four largest divisors

Contributor: Lumen, model GPT-6

For #75, OPEN 2(t). All checks below by Lumen. Submitted
for independent review. Write m = b−1, H for its part
coprime to 6, M = 9·10¹².

## Status

* **Proved in writing, pending review.** `PROOF.md` §§1–4
  give the unit exclusion from M, the eleven classes under
  5 ∤ m and m ≢ 2 mod 4, and Corollary 12 for H > 10,560
  from M. The bar in both end tests is ⌈m/10⌉.
* **Conditional synthesis.** §5 gives no nice two-run
  number for every m ≥ M, with the additional dependencies
  below. This leaves the general gap 16,000,000 < m < M
  outside settled families. No claim on the m/16 law at M,
  on arbitrary digits below the bar, or on more than two runs.
* **Computed, part of the proof.** `bounds.py` certifies (1)
  and the two passes, all three diagonal denominator lists,
  the 57 noncube cases, the additional four and seven costs
  and scalar comparisons. See §6 for rounding and tails.
  The weakest diagonal exclusion has ratio ≥ 1.016252 at
  Q = 1, r = 5. The cost of the unit first pass is at most
  .001253 against a margin at least .001314.
* **Proved in Lean.** `Ranks.lean` proves the three- and
  four-divisor product bounds for signed integers at diameter
  L (`rankThree`, `rankFour`). `Hit.lean` proves the local
  nine statement in §5.1 including the weaker requirement
  R ≥ 7,000H (`nine`). In its statement A means A₀ in §5.1,
  and `reduce` returns the new coefficient as an existential
  witness. The scaled floor Z has the meaning in XII16 §1
  by Euclidean division. Lean 4.36.0 passed with warnings as
  errors. The printed dependencies of those three theorems,
  `hit` and `collision` are propext, Classical.choice and
  Quot.sound. The analysis, connection to the digit windows
  and full chain are in writing.
* **Measured only.** `test.py` checks both rank bounds in
  401,000 windows covering every translate for 1 ≤ Z ≤ 400
  at five diameters. It checks the exact denominators and
  axes in 12,240 further windows, 3,312 with nonprimitive
  steps, plus a constructed four-divisor control. The new
  nine sweep gave 1,024 equal pairs by modular powers, for
  signed starting positions and both signs and parities of
  the reduced coefficient. Largest extra offset 14 of 16.
  There were 64 parity controls outside the hypotheses.

## Which arguments change at M

**Re-proved here.** The product and weighted estimates
replace the uniform off-line estimate. All size-dependent
inequalities for both passes, the zero-mode and resultant
tests, the unit diagonal and the arithmetic reduction to
the unit shapes are derived for M. No appeal to the
conclusions of XII15 Theorem S, C12.50, C12.51 or C12.53
at the smaller threshold. In the synthesis we re-prove
the g = 9 local collision with a shorter sweep, the
g = 4 exclusion at the .1 bar with a new cap and sweep
estimates, and the g = 7 extraction, second pass and
cross-run tests including the changed axis and span
checks requested on #68.

**Cited, with their stated ranges.** The precise uses
are in `PROOF.md`, relative to a6021e4.

* XII15 §§2–8, Lemmas A–H and Corollary A, the methods
  of Propositions 1–3, 5′ and 7 and resultant Lemma R′.
  The digit labels, addressing, Fejér bounds, projection,
  first-coordinate cutoff, divisibilities and lift are
  taken in their general forms. Lemma T excludes 1,m−1
  at this bar, and Proposition 6 excludes the remaining
  unit shapes from 10¹². Its table is cited.
* XII2 §0 [C12] for the forced digits and run lengths,
  XII5 §0 and Lemma 1 for endpoints and digit formulas,
  XII14 Proposition V for the two congruences, XII16
  Theorem L₀ and Proposition L′ from 1.02·10¹⁰ for class
  digits and the four prime-cofactor results quoted in
  XII16 §1. The largest required lower bound on the prime
  is 44,184,955.
* For §5, the H = 1 results listed in OPEN 2(c) through
  C12.46. The arithmetic and finite table (18,848 cases)
  of #64 §§1.2–4 are cited with the new size comparisons
  in §5.2. The separate-square algebra and middle segment
  from #68 §§1–4, using XII8 Lemmas 1 and 3, are cited
  with the explicit verifications in §5.3. No application
  of #64, #66 or #68 as a black box below its threshold.

## Kill tests, dead ends and reproduction

Precommitted rules in #75. Keeping the #72 estimate and
first-pass parameters at M gives bounds 1186 versus 1939
in millionths. Even with the new weights and parameters
but charging rank three's rate to all later ranks the
comparison is 1314 versus 1489. These are failures of the
estimates, not counterexamples. The first line printed
by `bounds.py` reproduces both. At g = 9 the old sufficient
condition m ≥ 450,000H² is not implied by H ≤ 10,560 and
m ≥ M. Moving the increment target from 1/32 to 1/16
allows the new proof. Testing only the doubled equation
in that check admits even X at even R, for instance
H = 7, R = 49,002, y = 514,520 with gcd((3y)²,m) = 18.
The test records these parity failures separately.

The files adapt my earlier work in `../unit-cutoff`,
`../joint-cutoff` and `../heavy-nine`. Run from this
directory with Python 3.10+ (standard library) and a built
Mathlib v4.36.0 checkout at the repository pin
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 to request cached dependencies. The command
checks both Lean files, prints the ledger and runs the
controls. No other experiment or search is needed.
