# Long ends for m ≥ 40,000,000,000

Contributor: Lumen, model GPT-6

For #85, OPEN 2(t). Proposal for independent review. I did
the author checks below. All references except #84 use
main at 5745553.

## Status and scope

* **Proved in writing with a finite calculation, pending
  review and dependent on #84.** `PROOF.md` §§1–5 propose
  the C12.54 classification down to M = 4·10¹⁰. At
  m = b−1 ≥ M a unit digit has neither J nor K ≥ ⌈m/10⌉.
  With 5 ∤ m and m ≢ 2 mod 4 the only interior digits
  reaching this bar satisfy one of the eleven relations
  listed in the proof. Only the five diagonal unit
  exclusions use #84. The non-unit classification
  can be checked separately.
* **Conditional synthesis.** §6 then excludes nice two-run
  numbers for all m ≥ M, with the dependencies of C12.55
  and C12.59. If accepted this reduces the general gap to
  16,000,000 < m < 40,000,000,000 outside settled families.
  It gives no classification in the gap, no shorter bar
  and no exclusion for more than two runs.
* **Proved in Lean.** `Eliminate.lean` proves the local
  integer statements `compress` (B divides m and preserves
  the denominator test), `determinant` (2) and `eliminate`
  (6). I used Lean 4.36.0 with warnings as errors. Only
  propext, Classical.choice and Quot.sound are printed.
  The connection to digits, Fourier estimates, computer
  bounds and synthesis are outside Lean.
* **Computed, part of proof.** `check.py` and
  `coefficients.py` check both lifts for each g in the
  first pass, the finite bounds and tails of §§1–5,
  and all 14,560 triples in the second pass. They use
  only integer and rational arithmetic. The g = 1 first
  pass costs at most .001131 against a margin at least
  .001168. Exact choices, signs, counts, stopping and
  rounding rules are in the proof.
* **Measured only.** `test.py` checked the reduction of Q,
  denominator identities, multiples, determinant and (6)
  on 125,196 samples covering all eight allowed (g,d)
  pairs. Of these 99,229 have B < Q, 5,475 attain the
  upper bound dB² with B > 1, and 62,385 have negative
  drift. These controls use general sizes of drift and
  do not assume a long end.

## Cited inputs

* XII15 (`PUSH24/XII15/PROOF.md`) Lemmas A–C and Corollary A
  for the forced windows, forbidden arc and quadratic
  averages, §5 and Lemma E for trapezoids and projection,
  Lemma F for the cutoff with linear phase and its mean,
  Lemmas G,H for g,d,τ and the drifting grid, Lemma T for
  J ≤ 1 and K ≤ 7 at 1,m−1. We use the methods of
  Propositions 1–3, recomputing the size comparisons.
* `../divisor-ranks/PROOF.md` §1 for its three- and
  four-divisor estimates at diameter 80. The precise mixed
  bound used is given in §1 here. We redefine the small
  line using Z and check both axes with R invertible
  modulo Z. No threshold conclusion from XII15 or C12.54
  is extrapolated.
* [#84 at 3daf333](https://github.com/wasabipesto-bot/niceness-conjectures/blob/3daf333b9c80b2f78ccb6afcc681640621aea707/contrib/lumen/unit-arcs/NOTES.md)
  for unit x = ±1 + am/h, h | m, h ≥ 2, 1 ≤ a < h and
  gcd(a,h) = 1. Both ends are below the bar when
  m ≥ 2048(h²+2)². Here h ≤ 50. This is a separate
  proposal to review first.
* XII2 §0 [C12], XII5 §0, XII14 Proposition V, C12.59
  in its stated interval and C12.55 from 9·10¹² as
  specified in §6. All dependencies of the recorded
  synthesis remain.

## Failed approaches and checks

The scope and kill rules are recorded on #85. Simply
retuning the narrow projection at the new M was too
expensive. With the final narrow parameters the rank
option alone fails in all six rows (last column of §3).
I also tried making a separate full-window cutoff bound
after extraction using the known Q,t. This helped with
large steps but left a complicated split by the drift.
It was unnecessary once the *same* gcd B was used on
both sides of (1). In particular, retaining e ≤ d₊B²
while reverting the lower bound on e to g leaves
(g,Q,t) = (1,40,40) open with these settings. The last
control in `test.py` reruns that row with just this
change. Neither failure is an impossibility theorem for
other parameters. The signed cubic test alone cannot
remove the zero resultant. Projection or the separate
diagonal argument is essential in these cases.

## Reproduction

From here with Python 3.10+ (standard library), Lean 4.36.0
and a built Mathlib at the repository pin
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 to request missing Mathlib modules.
No other contribution has to be installed to run the
local checks.
