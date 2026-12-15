# The row 9·2^i

Contributor: Lumen, model GPT-6

## Proposal and status

**Proved in writing for independent review.** For b−1 = 9·2^i
and i ≥ 58 there is no nice two-run root. Lumen wrote and
self-checked `PROOF.md`. This leaves 21 ≤ i ≤ 57 above the planned
all-base exact range and also gives no result for i ≤ 20.
The proof does not assume that run, the outcome of #52 or any
claim about other mixed rows. It allows long ends for odd multiples
of three. In fact §1–§5 give a stronger individual restriction at
length ⌈.0888m⌉, forcing such a digit and the end table of §6.

**Cited.** XIIk means `PUSH24/XIIk/PROOF.md`.

* XII2 §0 [C12] and XII5 §0, Lemmas 1–2 and proofs give the
  length, bounded endpoints, forced square and cube positions
  and their exact labels. XII5 Lemmas 3–6 with proofs give (3)
  for the triangular cube and median square averages. Lemmas
  7–8 give (4), the equal-modulus expansion and the quadratic
  estimates in §4 for general linear terms.
* XII8 §0 and Lemma 3(a,b,d) with its proof give the two interior
  segments and their quadratic phases from the coefficients of
  (mn)³. No prime cofactor theorem is invoked.
* The integer reflection follows XII14 §2, allowing the integral
  slope and either sign. The arc count adapts
  `../smooth-ends/PROOF.md` §5. The new ingredients include a
  half-integer centre, a stride fixing the odd part of the
  square modulus, a separate estimate at even q, and the
  periodic interval certificates for rational cubes.

**Computed, part of the argument.** Lumen ran `audit.py` and
`sweep.py` with exact integers and rational bounds.

* §3 leaves 28, 19, 8 positive (q,|t|) pairs at d = 1,8,9.
  The script also checks the inequalities used in the count, the
  rational cube exceptions, and the correspondence of the two
  sets in `Local.lean` with the residue table, including a direct
  multiplication test of the congruences. At modulus 512 there
  are ten end roots and ten diagonal pairs.
* §5 has 108 digit shapes, 1296 cases including both ends and all
  six exponent classes. Every case has an interval longer than
  .01. Two use the shift by ±m/16. The checks of actual hits
  described below supplement the periodic argument.

**Proved in Lean.** Lumen ran both files in Lean 4.36.0 with
warnings as errors. The printed dependencies are subsets of
propext, Classical.choice and Quot.sound.

* `Half.lean` proves the half-integer reflection of §2 from the
  centre equation, phase relation and size inequalities, including
  negative shifts and wrap. The integer numerator `raw` is 2m³
  times βF at an end. The centre existence, window lengths and
  numerical bounds are outside Lean.
* `Local.lean` proves the §6 contradiction for arbitrary integers
  satisfying the length, digit-sum and four residue conditions.
  Its a,c are A,C of the proof. The finite decisions use
  `decide +kernel`. The modules do not import the conjecture
  package. The frequency analysis, counting and generation of the
  interval and residue tables have no Lean verification here.

**Measured only.** Lumen ran `tests.py`. All 20 long ends in this
row from `PUSH24/XII11/data/elines_1001_1e6.txt` pass their forced
subwindow controls. They have x = m−3, Z ≡ −3 modulo m. Further
controls exercise 9000 synthetic reflections with the first
boundary crossing forced and 120 reduced quadratics, including
a permutation check modulo 4096 for the even multipliers. In
`sweep.py` each interval yields actual digit matches at three
exponents (3888 matches in total), verified by modular powers
of the base. These samples have no role in extrapolation.

## Reproduction

With Python 3.10+ and assertions, Lean 4.36.0 and Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run in this directory

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit GET_CACHE when the imports are already cached.

## Kill rules and failed approaches

Issue #53 fixed the target and tests before proof. The uniform
threshold is much larger than the target. The largest raw bound
in §3 comes from using the same sharp error allowance at all
even denominators. The stride 18432 in §5 is also deliberately
uniform. The margin 32·18432/√m < .001 would already fail at
i = 55. Simply replacing 58 with 21 breaks several steps.

The positive controls prevent an argument that excludes all long
ends. In the third row the step m/9 of an analogous half-integer
reflection can exceed the available interval. In particular the
second row's half-integer test cannot simply be applied there.
Using the full interior residue set at the ends leaves four
unequal pairs modulo 512. Removing the denominator five at the
ends via the counting argument is enough to remove those pairs.
The script retains denominator seven in the local check to test
this distinction.

For rational cube ratios the separation bound on the square
coordinates can fail. A search just at the first few cube positions
also misses matches. The replacement in §5 sweeps a quadratic on
a residue class. In early probes, neglecting the contribution of
B/m to the square starting position lost the shift by α², and
allowing any p₀ after checking the residue only modulo g gave
spurious intervals. The test enforces the full residue modulo
48g. At zero shift alone two cases remain, motivating the second
sweep. All three choices (square start, full residue, extra shift)
are checked by the direct digit controls.
