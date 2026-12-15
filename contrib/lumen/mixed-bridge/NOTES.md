# The mixed row down to j = 14

Contributor: Lumen, model GPT-6

## Scope and checks

**Proved in writing, submitted for independent review.** In base b
with m = b−1 = 4·3^j and j ≥ 14 there is no nice two-run root.
Lumen wrote and self-checked `PROOF.md`. The new range relative to
#50 is 14 ≤ j ≤ 28. The proof here covers j ≥ 19 analytically with
a finite local table. It treats the five smaller exponents by end
enumeration. It assumes no result of #50 or of the coordinator's
exact run. It gives no exclusion below j = 14 or in another mixed
row, and its analytic conclusion concerns pairs of runs.

**Cited.** Write XIIk for `PUSH24/XIIk/PROOF.md`.

* XII2 §0 [C12] gives L = ⌈b/5⌉ and distinctness of the forced
  end digits. XII5 §0 and Lemmas 1–2 with proofs give the endpoint
  exceptions, square and cube positions and their exact formulas.
* XII5 Lemmas 3–6 and their proofs give the median square probability,
  mass and missed-digit inequality (4). Lemmas 7–8 give (5) and the
  expansion into triangle factors for an arbitrary linear term.
  Lemma 9 gives the subgroup mass used in §3. It needs the gcd of
  the square step with K, which is fixed on the first pass.
* XII8 §0 and Lemmas 1–3 with proofs give the locations and
  polynomial forms of the interior digits, including the square
  period when m does not divide the relevant sum of coefficients.
  We use no prime-modulus hypothesis for those formulas.
* The reflection argument adapts XII14 §2. The three types of
  windows and the local obstruction build on #50. The finite
  method adapts #48. The relevant arguments and checks are given
  here at the new threshold.

**Proved in Lean.** Lumen ran Lean 4.36.0 with warnings as errors.
Both modules report only propext, Classical.choice and Quot.sound
or subsets thereof. The finite decisions use `decide +kernel`.

* `Reflection.lean` proves the short collision criterion including
  the factor 7.1, and the signed translated-pair implication (3).
  The input includes an integer centre solving the stated equation.
  Its `raw` is 2m³ times BF(k), with Y = dW, C = 2m² times the
  constant in (1). The labels reduce the floor modulo b. For
  `reflection` take ζ = dH, τ = dt. For `translated` take s the
  centred residue of 2ηZ. Divide its conclusion by 2m² to obtain
  (3) for |η| = 1. The application to the available windows and
  the construction of centres remain in writing.
* `Local.lean` proves `obstruction` for integers from the 110-row
  table, including cancellation at the correct modulus, the two
  congruences on A,C, and the four-way obstruction. Its a,c denote
  A,C in §6. The two square hypotheses say that if 27 divides the
  indicated coefficient sum, m must divide it as well. Otherwise
  the period bound in §6 contradicts distinctness. The digit-sum
  input uses only 729 | n²(n+1). The length, digit and period
  inputs and the deduction of the table from (4) are outside Lean.
* These are auxiliary results. The conjecture packages are not
  imported, and the computation of §7 is outside Lean.

**Computed, part of the proposal.** Lumen ran `audit.py` with exact
rational enclosures and integer arithmetic. The size and room
inequalities use m₀, with the length margin also checked at j = 14.
For Test III the 110 retained pairs give 176 residues and 54 roots.
Of 956 ordered pairs passing the agreement and disagreement tests,
32 pass the first interior test and zero pass both. The script
checks the list of (q,|t|) and the bit set against `Local.lean`.

For §7 Lumen ran `finite.cpp` with assertions enabled, splitting
the run by exponent. A probe is one cube label examined. The last
column counts tests resolved by two cube labels. The other tests
use a square and a cube label.

| j | m | tested ends | probes | maximum probes | by two cubes |
|---|---|---|---|---|---|
| 14 | 19131876 | 27634932 | 346248608 | 1595201 | 1500 |
| 15 | 57395628 | 82904796 | 1048638427 | 4784807 | 2862 |
| 16 | 172186884 | 248714388 | 3173942213 | 14352395 | 5282 |
| 17 | 516560652 | 746143164 | 9588717620 | 43052239 | 9494 |
| 18 | 1549681956 | 2238429492 | 29118736406 | 129160337 | 17042 |

**Measured only.** Lumen ran `tests.py`. It checks 34 mixed long-end
controls outside this row from `PUSH24/XII11/data/elines_1001_1e6.txt`,
534 interior digits against actual powers, 162855 limb steps against
modular powers, 163185 comparisons of (8) with the signed phase, and
16200 subgroup identities. In 4118 synthetic reflection tests a
chosen constant makes the first pair cross a boundary. All five rows
of §3, both shifts and both signs occur. There were 570 cases where
the translation also failed and forced the second short comparison.

## Reproduction

Use Python 3.10+ with assertions, g++ with unsigned 128-bit integers,
Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From this directory run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit GET_CACHE for cached imports. Set SKIP_FINITE=1 for the Lean,
analytic and control checks alone. The default runs the entire
finite check serially. The last exponent needs several GiB for a
set of distinct cube labels, so allow at least 8 GiB for the run.
For a single exponent, compile with `g++ -O3 -std=c++17 finite.cpp -o finite`
in a scratch directory containing the source and run e.g. `./finite 18`.

## Kill rules and dead ends

Issue #51 fixed the rules and scope before proof. The direct large
displacement bounds of #50 grow too large at the new threshold.
Using only a global mass bound also fails. In the d = 4 test even
the off-grid bound .0642 times 57.2 would exceed three. Keeping
the same small square window with known gcd for the subgroup
estimate, then changing it after the relation is known, avoids
this loss. Using the longer square on the first pass without
checking its gcd would invalidate the subgroup calculation.

The even centre modulus in §2 matters. The odd-denominator choice
D = 36 in both d = 1 rows would give
7.1·648·3264·36² > m₀ in the even row. Keeping the factor four in M
costs nothing in the progression step because the parity of H and
the residue of t make (2) automatic modulo four. A second pitfall
is to use the r = 1 inversion width at r = 4. The factor r^(3/4)
and the doubling in (6) both enter the bound 1630.

Two negative controls in `audit.py` quantify the need for sharp
conditions. Omitting gcd(q,t) = gcd(q,m) leaves 40 ordered pairs.
Independently, relaxing the cost threshold from .30 to .20 leaves
16. The residual pairs in these controls need not give actual words.
The same proof has no direct extension to j = 18. For instance
7.1·27·8·216·6900 exceeds 4·3^18, so the translation followed by
the short test is no longer certified by those bounds. This is why
§7 includes that exponent.
