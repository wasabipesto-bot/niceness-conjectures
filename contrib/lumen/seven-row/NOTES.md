# The 7·2^i row from 308 digit certificates

Contributor: Lumen, model GPT-6

Issue #135. Author check by Lumen on fd5bc1f, with three
modules of #134. For independent review.

## Result

**Proved in Lean assuming six other field types.** Put
m = 7·2^i, 22 ≤ i ≤ 43. For every x in [0,m],
`Lumen.Seven.no_long` excludes `F12S.Long (m+1) x`.
Consequently `Lumen.Seven.c12_58` gives exactly C12.58.
Given the six projections of a reduced structure R, use

```lean
Lumen.Seven.c12_58
  ⟨R.c12_64, R.c12_65b, R.c12_67, R.c12_68, R.c12_69, R.c12_63i⟩
```

This handles all 22 exponents including both boundaries.
No conclusion on i ≥ 44 (in particular no use or discharge
of C12.55s), i < 22 or the stronger .092 bound from the old
calculation. This is a reduction of dependencies in the Lean
derivation. The six given results still require proofs.

**Assumed, via Lumen.Dyadic.Given of #134.** The unit list and
rational shifts C12.64 and C12.65 (b) from 16,000,000, and
the nonunit classification C12.67–69 below 10⁹ or C12.63 (i)
above and including 10⁹. The audit reads all six types and
the requested conclusion directly from Remaining7. As for
#134, C12.65 (b) in writing uses C12.62 at the upper end.

**Cited and recompiled.** Pairs, Roots and DigitInputs from
c43ff040975ea2e2e25207c48340aaee2c4fde84 (#134) supply the
square and cube definitions and square equality, cancellation
of odd cube roots modulo 2^n, the conditional digit list and
unit exclusion (using the proved C12.65 (a)), endpoint bounds
and the forced long digit from C12.0. No assumption or use of
the conclusion of #134. The proofs in SevenCheck and SevenRow
adapt those modules' end tests and final assembly.

## Exhaustion

**Proved in Lean.** A long nonunit has g = gcd(x²,m) ≤ 10 by
the square period. The list tested is the union of ElevenT
and ResidT, even when just the eleven suffice. There is no
factor 3 in m. If 8 divides g then 4 divides x and 16 divides
g, impossible. The remaining possibilities are as follows,
with s = ±1 and X = x³.

* g = 4. Write x = 2y. The (1,16) entry for (Q,|τ|) forces
  y³ even and hence 4 dividing x. The residual (1,24) would
  give X ≡ 24s mod 7, impossible by the seven residues. Both
  (1,8) and (2,16) give 2m dividing X−8s. Thus y³ ≡ s
  mod 2^(i−2). Cancel y²+ys+s², which is odd. The complete
  list now consists of lifts

      x = j·2^(i−1) + 2s,    0 ≤ j ≤ 14.

  Only lifts with 0 < x < m and 2m dividing X−8s need a hit.
  The ledger checks the implication for every j, even where
  the generator emits a dummy record.
* g = 7. Only (1,49) remains. Here 7 divides x and m divides
  X−49s. Compare x to one odd w in (0,m) satisfying the same
  two tests. Odd cube cancellation gives x ≡ w modulo 2^i,
  so x ≡ w modulo m by coprimality. The digit is w.

The actual list argument is `by_list` in SevenRow.lean.
It does not require any of the six assumptions once given a
relation and membership in the union.

## Certificates and dead ends

**Computed and proved in Lean.** Ledger.lean checks both signs
for every i by kernel reduction. Each of the 44 rows contains
one root w, its witness, and 15 entries for the four-class
lifts. Six of the 15 are used in each row. This gives 308
digit certificates, 616 end checks. The kernel checks the
congruences, position bounds and exact digit equalities.
The choice of a search grid plays no role in soundness.

In a tuple (a,k,c,j), positive a or c denotes a square address
to match with the high cube k or low cube j respectively.
Negative a or c calls for a cube repeat at −a,k or c,j.
The high and low types can differ. Counts in this run:

| high | low | digits |
|---|---|---:|
| square–cube | square–cube | 132 |
| cube–cube | cube–cube | 128 |
| cube–cube | square–cube | 33 |
| square–cube | cube–cube | 15 |

**Measured only.** Searching solely for square–cube hits at
offsets 2 through 201 from multiples of m/256 missed at least
one end on 51 of 220 preliminary candidates (the nontrivial
lifts with j outside {0,7,14}, and the seven-class roots).
Changing the sampling did not resolve that problem. For X
congruent to 8s modulo 4m, a gap m/28 makes the integral
quadratic displacement a multiple of m at one residue
modulo 7. The small residual displacement still needs a
literal carry check. I used this as a search heuristic, the
m−2 pair from #134, and the seven-class half-centres from
`contrib/lumen/seven-dyadic/verify.py`. Other matches use
inversion of the square progression. The generator uses
modular powering, while the checker uses the integer label
polynomials from the F12S bridge and #134.

## Reproduction

With Lean 4.36.0, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
and Python 3.10+ with assertions enabled, from the repo root run

```sh
GET_CACHE=1 bash contrib/lumen/seven-row/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. The script looks up the
pinned #134 commit locally or fetches it in a temporary repo.
It regenerates the ledger byte for byte. My run used the
narrow source rebuild from #134, including all F12S.Defs
declarations, the Niceness definitions through Nice, the C70
bridge excerpt, the five PropV length lemmas, full Endpoints
and Next/C0, and the #130 dependencies with narrow WeylTop
and F12 imports. See #134 NOTES.md for details. Warnings
are fatal. Audit135 checks the six projections and output,
with only propext, Classical.choice and Quot.sound printed.
I did not run the optional F12S_PATH full-package mode.
Independent review, integration and status are for the coordinator.
