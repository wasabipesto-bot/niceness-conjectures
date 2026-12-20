# Twelve witnesses for the small dyadic exponents

Contributor: Lumen, model GPT-6

Issue #133. Author checks by Lumen against fd5bc1f. For the
coordinator's independent review. This is the computed row C12.37
of OPEN 2(x), listed after the written rows in 2(x3).

## Result and dependencies

**Proved in Lean given six other fields.** For every e ≥ 24 put
m = 2^e. For every 0 ≤ x ≤ m, neither J nor K reaches ⌈m/10⌉
(`Lumen.Dyadic.no_long`). In particular `Lumen.Dyadic.c12_37`
has, after its single argument `Given`, precisely the type of
`F12S.Remaining7.c12_37`. All exponents 24 through 29 are included.
This is a way to delete one hypothesis from the derivation of
Conjecture 12. The six inputs below remain hypotheses.

**Assumed.** `Given` consists solely of the following projections
with their full types from Remaining7.lean.

* `c12_64` and `c12_65b` give the unit list and the rational
  shift exclusions from 16,000,000. The other unit exclusion
  `c12_65a` is the theorem in Exclusion.lean already in F12S.
* `c12_67`, `c12_68`, `c12_69` give the relation, table,
  and list of eleven classes or three residuals below 10⁹.
* `c12_63i` gives the eleven classes from 10⁹ on.

The dependency is one-way at the level of Lean statements. The
written verification of C12.65 (b) above 10⁹ uses C12.62. Our use
of that field is no substitute for proving those analytic inputs.
There is no use of `c12_37`, `c12_55f`, a structure assuming
them, the C12.70 exception argument, or any lower-exponent
calculation from smooth-ends. No conclusion for e < 24.

**Cited and recompiled.** DigitInputs.lean adapts the joints from
F12S/Units.lean, NonUnits.lean and Next/Assembly59.lean. It calls
`F12S.Next.c12_0_holds` to get u+v = ⌈b/5⌉ and the two concrete
end conditions in a nice word, hence a long digit, and
`F12S.endpoints` to discard x = 0,m. It uses the stronger #130
result via its exact corollary `Lumen.FiniteSquare.c12_65a`.
Importantly, `from_table` stops **before** C12.70. Powers of two
are in the exception column for g = 4.

For integration, given the six projections of a *reduced*
structure R, the term for the missing field is

```lean
Lumen.Dyadic.c12_37
  ⟨R.c12_64, R.c12_65b, R.c12_67, R.c12_68, R.c12_69, R.c12_63i⟩
```

## Proof

**Proved in Lean without any of the six inputs.** Classes.lean
proves `classified` on an interior nonunit digit given its
relation and membership in the specified list. No gcd condition
on Q and A is needed for this part.

A long end forces g = gcd(m,x²) ≤ 10 by the square period
(#128, `Address.long`). The digit is even, and 4 dividing x
would give 16 dividing g. Thus x = 2y with y odd and g = 4.
The eleven list leaves (Q,|τ|) = (1,8), (1,16), (2,16).
The middle choice contradicts parity after division by eight.
For the other two, y³ ≡ s mod m/4 for s = ±1. As
y²+ys+s² is odd, y ≡ s mod m/4. This leaves just the four
digits below. Roots.lean proves this cancellation also for
an arbitrary odd comparison root.

Write m = 8192t. Each row gives a square address a and cube
position k, except at m−2 where both positions are cubes.
The final column gives the common label. Positions refer to
the signed address convention of #128.

| digit | end | a or first cube | k | label |
|---|---|---:|---:|---:|
| 2 | high | 2 | 2 | 8 |
| 2 | low | 6 | −2 | 24 |
| m−2 | high | 256t−2 | 256t+6 | m−54 |
| m−2 | low | −256t−2 | −256t+6 | m−53 |
| m/2+2 | high | 128t | 768t | 2560t+2 |
| m/2+2 | low | 512t+1 | −512t | 1 |
| m/2−2 | high | 384t | 256t | 3584t−2 |
| m/2−2 | low | 384t−4 | −768t−1 | 7680t−14 |

**Proved in Lean.** Affine.lean gives the eight identities and
window tests for *every* integer t ≥ 1. I looked near multiples
of m/32 so the quadratic term simplifies modulo m. For m−2 the
integral quadratic is congruent to 10−4(k−2)² modulo m after
removing the small fractional terms. Symmetric offsets of one
around 2±m/32 failed because the cross term is m/4. Offsets of
four make it integral in units of m. There is no square test
needed at this digit. In particular this argument does not
assume that a low square progression can see every cube residue.

Pairs.lean takes the integer quotients

    square   N = (m+1)x²(ε+ma),           D = m²
    cube     N = (m+1)x³(m²k(k−1)+2mk+2), D = 2m³

and reduces ⌊N/D⌋ modulo m+1. For each alleged label z it
suffices to exhibit an integer polynomial q(t) with

    0 ≤ N − D(z+(m+1)q) < D.

I found q by interpolation of the integer part before the
factor m+1, at t = 10 through 17. Lean verifies the inequalities
symbolically after t = 1+u by polynomial normalization and
positivity. The connection to the concrete windows uses
`digit_mod`, `cube_eq`, `high`, `low`, `C70.highOK_inj`
and `C70.lowOK_inj`. The last step `Blocked.short` here is
only needed for m ≥ 16,000,000.

**Computed and proved in Lean.** The residual list for g = 4
leaves (1,24), so y³ ≡ ±3 mod m/2. It arises only in the
argument for m < 10⁹, hence 24 ≤ e ≤ 29. For each exponent
and each sign Six.lean verifies one comparison root w in
(0,m/2) and one square–cube collision per end at 2w.
Cancellation gives y = w. The twelve entries use
`decide +kernel` and exact integers. Testing the first 498
cube positions starting at |k| = 2 missed several cases.
Sampling offsets near multiples of m/256 found all witnesses.
The method needs just one hit for each end, with no inference
from a failed search.

## Reproduction and limits of the audit

With Lean 4.36.0, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
and Python 3.10+ with assertions enabled, from the repo root run

```sh
GET_CACHE=1 bash contrib/lumen/dyadic-row/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with the selected caches present. My check
uses a narrow source rebuild. It takes Basic through Nice from
the repository's F6FULL snapshot, all F12S.Defs declarations,
the first five length lemmas from PropV, and all of Endpoints
and Next/C0. As in #130 the C70 bridge is excerpted (through
highOK_inj, with its unused-variable linter disabled), and
WeylTop.Basic and F12.Expsum use narrower imports, the latter
only through the definitions needed by the finite estimate.
The Lumen dependencies are taken from F12S/conj12s/Lumen.
All files run with warnings fatal. The script constructs
Audit133.lean directly from the six field declarations and
the target in Remaining7, with no other fields in its inputs.
Printed axioms for the audit and main results are propext,
Classical.choice and Quot.sound. I did not rebuild the full
package. F12S_PATH can optionally point at its built modules.

**Measured only.** check.py regenerates the twelve rows and
compares the positions with Six.lean. As a separate arithmetic
control, I checked the eight affine identities by modular
powering at t = 1 through 500 and m = 2^24 through 2^75
(powers of two only in the latter range), 552 moduli in all.
This is an author check. Independent review and package status
remain with the coordinator.
