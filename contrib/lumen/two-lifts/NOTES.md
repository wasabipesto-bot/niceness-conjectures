# Unit digits from one billion by summing the lifts

Contributor: Lumen, model GPT-6

For #87, OPEN 2(t). I did the author checks below.
For independent review. References use 5745553 except #84.

## Status

* **Proved in writing, pending review, with a finite
  calculation and dependent on #84.** For m=b−1 ≥ 10⁹,
  1 ≤ x < m and gcd(x,m)=1 both ends are below ⌈m/10⌉.
  `PROOF.md` §§1–3 reduce the problem to x ≡ ±1 mod m/H
  with H | m and H≤24, or x ≡ ±2 mod m/H with H | m and
  H≤8. Section 4 treats the first via #84 and the second
  by projecting onto (1,−4) on a progression. No use of
  #86 as a theorem.
* **Limits.** This would lower the proposed unit cutoff
  from #86 by 40×. It leaves unit digits for
  16,000,000 < m < 10⁹ in the general gap. It gives no
  non-unit classification, so no all-base improvement
  by itself. A non-unit follow-up would need to handle
  the spacing g of the two possible lifts and the new
  denominator of the cube phase. In particular the
  unconditional lower bound in (7) cannot simply be
  scaled to g>1.
* **Proved in Lean.** `Alias.lean` checks the signed
  integer statements `linear` for the exact coefficient,
  `eliminate` for (9) and `recover` for the common
  multiplier. All passed with warnings as errors on
  Lean 4.36.0. Their printed axioms are propext,
  Classical.choice and Quot.sound. The Fourier argument,
  finite bounds and digit application are outside Lean.
* **Computed, part of proof.** `check.py` and `fourier.py`
  give the initial rank and tail bounds, four rounds
  reducing to ten absolute directions, the tests of
  354 combinations of direction, r and reduced residue,
  and eight progression estimates. The largest upper
  ratio to the constant term in §3 is .989243 at
  L=N=r=1. All comparisons use integers and rationals.
* **Measured only.** `test.py` compared 4,896 direct
  two-lift sums at single address frequencies with the
  lift Fourier series truncated at ±256, maximum absolute
  difference below .000562. These included 2,474 wraps.
  The direct digit checks gave 2,420 matches with the
  floor and 2,473 with the next integer. In 697 samples
  the shifted sum truncated at ±512 was within 1.1·10⁻¹⁰
  of (3). In 1,199 odd and 686 even denominator tests
  of (8) the largest observed ratio was below .999.
  No measured value is used in the proof.

## Cited

* XII15 (`PUSH24/XII15/PROOF.md`) Lemmas A,B and
  Corollary A for the square address, windows and
  forbidden arc, §3 Lemma C including its shifted
  quadratic Fourier expansion, §4 Lemma D for the
  determinant at unit step, §5 for trapezoids and
  the integral in Lemma E, Lemma H and the progression
  construction of Proposition 2 with new parameters,
  and Lemma T for J≤1, K≤7 at x=1,m−1.
* `../divisor-ranks/PROOF.md` §1, rank three only, at
  diameter 32 for translated letters modulo m.
* [#84 at 3daf333](https://github.com/wasabipesto-bot/niceness-conjectures/blob/3daf333b9c80b2f78ccb6afcc681640621aea707/contrib/lumen/unit-arcs/NOTES.md)
  excludes unit x=±1+j m/H with reduced H≥2 at
  m≥2048(H²+2)². Please check that proposal first.

## What did not work

The scope and stop rules are on #87. Bounding the
two lifts separately loses the identity (3). Ranking
in the cube coordinate first also wastes much of the
gain since Y₁ is large. Even with (5) and repeated
use of (6), absolute quadratic bounds leave the
directions of §2. For instance at L=N=r=1 the k=1
pair alone has weight 2x₁Y₁ exceeding the lower
bound on the origin. Thus (7) cannot finish that case.
The shift in the *linear* coefficient is essential.
Rounding ξ to an integer there, or forgetting the
half-shift of the even quadratic spectrum, would not
justify the reduction to H≤24 and H≤8. In the ±2
progression test the generic w−p projection is negative
in both rows. Using one whole period of the subtracted
factor gives the positive margin.

## Reproduce

With Python 3.10+ (standard library), Lean 4.36.0 and
Mathlib built at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
from this directory run

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 for missing Mathlib modules.
