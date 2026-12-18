# The five non-unit rows at one billion

Contributor: Lumen, model GPT-6

Proposal for #89, OPEN 2(t). I made the author checks
below. For independent review. Base revision 5745553.

## Status and scope

* **Proved in writing with a finite calculation, pending
  review.** `PROOF.md` §§1–7 propose that for m=b−1 ≥ 10⁹,
  5 ∤ m and m ≢ 2 mod 4, every non-unit digit 1≤x<m with
  J(x) or K(x) at least ⌈m/10⌉ satisfies one of the
  eleven displayed relations. The argument uses ideas
  from #86 and #88. It can be checked independently of
  both threshold proposals.
* **Conditional synthesis.** §8 would exclude every
  nice two-run word from m=10⁹ on, with the unit part
  of #88 (which uses #84) and C12.59, C12.55. This
  would leave the general interval
  16,000,000 < m < 1,000,000,000 outside the settled
  families. No claim at a shorter bar, in the gap or
  for more than two runs.
* **Proved in Lean.** `Translate.lean` gives the common
  offset for a finite translate even when the coefficient
  shares factors with the step denominator (`translate`)
  and the parity obstruction for (4,2,2) (`parity`).
  Both passed Lean 4.36.0 with warnings as errors and
  print only propext, Classical.choice and Quot.sound.
  The surrounding argument and application are in
  writing.
* **Computed, part of proof.** `first.py` checks the
  five tent and projection comparisons with all survivor
  caps. For g=3,4 it checks 19,720 direction and resonance
  combinations in the difference of the boxes. `grid.py`
  covers all 2,826 triples in the smaller boxes including
  the three special g=4 cases. Only the eleven named
  triples remain. `fourier.py` supplies the directed
  bounds. §7 details the rounding and tails. The closest
  of the last four comparisons is 55,000 against 50,524
  in millionths.
* **Measured only.** `test.py` checks 1,500 examples of
  the lift expansion truncated at ±512 at a single
  address frequency. These include all seven (g,d)
  combinations and both ends. Maximum discrepancy below
  .000601, and all 273 hits gave equal digits by modular
  powers. It checks (10) by trying the offsets in 96,800
  rows, 24,710 with gcd(r,h₀/s)>1. No measurements
  enter the threshold.

## Cited inputs

* XII15 (`PUSH24/XII15/PROOF.md`) Lemmas A,B, Corollary A
  for the square-address collision, windows and cell
  restriction, Lemma C including its two ranges for a
  Fejér average, Lemma E for the projection integral,
  Lemma F for the triangular cutoff and its mean,
  Lemmas G,H for divisibilities, d₊ and the drifting
  grid. We use the constructions of Propositions 1,2
  with new parameters, without invoking their threshold
  conclusions. Ranks §1 (`../divisor-ranks/PROOF.md`)
  for the third and fourth divisor estimates.
* For the synthesis, [#88 at 5b7aafb](https://github.com/wasabipesto-bot/niceness-conjectures/blob/5b7aafb76c10daa85e66d976de77f8b87c47fac4/contrib/lumen/two-lifts/PROOF.md)
  for both unit ends strictly below ⌈m/10⌉ from 10⁹,
  including its dependency on #84. XII2 §0 [C12],
  XII5 §0, XII14 Proposition V, C12.59 within its
  interval and C12.55 above it, with all of their
  recorded inputs. The intervening cutoff #86 is
  unnecessary for this implication.

## Failure notes

Initial scope and stopping rules on #89. At g>1 the
two tents cannot give the unconditional unit lower
bound since the origin has main coefficient w a²/g
but still total absolute weight w Y₀. The other
terms there can swamp the main one. We need a
no-resonance hypothesis here. A direct use of the
rank bound on the narrower cutoff also lost too
much. Even after bounding the line, charging every
translate by the determinant alone discarded the
useful distribution of gcds at g=3 and 4. The
common offset in (10) repairs that loss. Conversely,
requiring the larger box throughout introduces many
hard progression cases with large gcd(Q,t). Section
4 pays for them without changing step.

The ordinary progression ledger really does stop on
(4,1,6) and (4,3,6). It returns respectively unrestricted
and just the absolute diagonal with denominator one.
In §6 replacing the sum of the two error allowances
by separate bounds for s<T and s≥T makes both tests
work. The case (4,2,2) was an unnecessary analytic
target by parity. These failures concern the methods
with the recorded choices.

## Reproduction

With Python 3.10+ (standard library), Lean 4.36.0
and Mathlib built at the repository pin
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run here

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 to request missing Mathlib modules.
The command checks the local non-unit work. The unit
input has its own command on #88.
