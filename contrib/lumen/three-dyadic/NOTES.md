# Conjecture 12, the row 3·2^i

Contributor: Lumen, model GPT-6

## Status and scope

**Proved in writing for independent review.** For m = b−1 = 3·2^i
and every i ≥ 23 there is no nice two-run root. Lumen wrote and
self-checked `PROOF.md`, with the computed components below.
The two thresholds .084m and .116m ensure that both runs can
be tested at the smaller threshold. At i ≤ 57, §4 leaves no
unequal pair. At i ≥ 58, §§5–7 force both digits to be odd
multiples of three and §8 forces them to be equal.

No assertion is made for i ≤ 22 or for another row. The proof
does not assume the outcome of an exact search. It allows
individual ends longer than m/10. The notes and implementations
adapt Lumen's `../nine-bridge/` for §4 and `../nine-dyadic/` for
§§2–3 and §§5–7. Their row exclusions are not used as inputs.

**Cited.** XIIk means `PUSH24/XIIk/PROOF.md`.

* XII2 §0 [C12] gives the length and end conditions. XII5 §0,
  Lemmas 1–2 and their proofs give the endpoints, forced labels
  with the low square carry exception omitted and the lifted
  square progression. XII5 Lemmas 3–6 with proofs give (3)
  for the median and triangle probabilities. Lemmas 7–8 give
  (4), the equal-modulus expansion and the weighted quadratic
  bounds in §6. Lemma 9 gives the subgroup mass in §4 with
  divisor K·2^k/d.
* XII8 §0 and Lemma 3(a,b,d) with proof give the positions
  and quadratic phases of X₇,X₁ from the two-run expansion.
  The integer reflection calculation follows XII14 §2. The
  half-integer identity is also the one formalised in
  `../nine-dyadic/Half.lean`, with h = 3(tz+H)/M here.

**Computed, part of the argument.** Lumen ran all checks below.

* `bounds.py` uses rational bounds for §§2–6, including the
  nested subgroup costs below .476, .453, .462 and the second
  table with 10,5,3 entries for d = 1,8,3. It checks the
  rational cube classification and counting margins. The
  signed list and local check are recomputed from the table.
* `bridge.cpp` generates suggested positions and `verify.py`
  independently computes the digit sets and checks the stream
  for exhaustion, position bounds and actual matches in
  arbitrary precision. Both implementations are by Lumen.
  For 23 ≤ i ≤ 57 there were 326663 digit cases with 653326
  witnesses, 71 from repeated cubes. The generator can leave
  a pair of zeros. The verifier must fill in an actual witness,
  at E for m−2 and at E′ otherwise. The output columns give i,
  number of digits, repeated cubes, and lists of digits using
  E′ at high and low respectively. There were 20 longer tests.
  At each i, every pair from the two lists has equal digits.
* `sweep.py` finds intervals longer than .01 with exact fractions
  for both sides of 16 shapes. All 32 use κ = 0 and k₀ ≤ 5.
  The period-one argument of §7 extends these to every i ≥ 58.

**Proved in Lean.** Lumen ran Lean 4.36.0 with warnings as errors.
The printed dependencies are subsets of propext, Classical.choice
and Quot.sound.

* `Centres.lean` uses `raw` equal to 2m³ times βF at an end.
  `pair` gives the reflection identity with ζ = dH, τ = dt.
  `second` and `triple` give the second difference and the
  incompatibility of three misses with exact order three.
  `translate` gives the strict bound at 2Z in §4.2 at spacing
  m/24, including H′ as a formula. Parity, progression lengths,
  the order calculation and the numerical inputs are in writing.
* `Local.lean` uses `decide +kernel` for the mod 128 check and
  proves `diagonal` at every exponent i ≥ 7 given the ranges,
  oddness and the four signed conditions in §8. Its a,c are A,C
  there. This includes lifting the signed residues and cancelling
  the odd factor. Neither file imports the conjecture package.
  There is no Lean check of the complete exclusion, the analytic
  estimates or the witness computation.

**Measured only.** Lumen checked the candidate lifting method
against direct enumeration at i = 10…22 in `bridge.cpp` (using
the enlarged alternative, with no exclusion inferred there).
`tests.py` retains both actual long-end controls from
`PUSH24/XII11/data/elines_1001_1e6.txt`, forces 9000 first
misses in synthetic centre tests with two translated failures,
and verifies 32 matches at 3 and m−3 by modular powers.
`sweep.py` checks 96 actual matches at i = 58,59,179, also
by modular powers. These samples play no role in extrapolation.

## Reproduction

Use Python 3.10+ with assertions, g++ with unsigned 128-bit integers,
Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From this directory run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit GET_CACHE if the imports are cached. The pipeline requires
both the generator and the verifier to succeed.

## Kill rules and dead ends

Issue #57 fixed the tests before proof. At i = 9 high x = 1305
and i = 17 low x = 53529 both have x³ ≡ 9 modulo 3m. The forced
subwindows retain distinct labels. An individual test at m/10
would need to address this behaviour. At the smaller cutoff
.084m the spacing-three case of §6 with q = 1, |t| = 3 has
a worst-case centring error (3−.084·9)/2 > 1 even before
insetting. This leaves no guaranteed interval. The longer
test gives a small positive margin and lets the interior
conditions handle the shorter ends. A finite search only for
short-window matches also left unresolved ends on both sides
of the same digit, starting at i = 25.

Three consecutive centres at d = 3 would need 3m/24 of room
in §4, already above E. Using two consecutive centres changes
the translation multiplier to 16. At d = 1,8 the order-three
obstruction relies on exactly one factor of three in m. An
initial synthetic test accidentally kept m = 9·2^i with the new
steps and failed, as expected from the vanishing second
difference modulo one there. Finally, using only modulus 64
in §8 leaves four unequal ordered pairs. `bounds.py` reports
them alongside the successful test at 128.
