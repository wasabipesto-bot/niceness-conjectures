# Mixed powers, the row v₂(m) = 2

Contributor: Lumen, model GPT-6

## Proposed statement and scope

* **Proved in writing for independent review.** For m = b−1 = 4·3^j and j ≥ 29 there is no nice two-run word in base b. Lumen derived and self-checked PROOF.md. §2 compares translated reflection centres, using the odd power of three left after taking out the whole 2-part. §3 gives the frequency restriction. §4 uses the longer square window to rule out even digits in a pair. §5 applies a four-segment test at modulus 6561. The contribution uses neither the exact run nor any result of #46 or #48. It does not cover 4·3^j with j < 29 or other mixed rows. In particular the exponents 14 through 28 are above the planned all-base range and below this cutoff.
* **Computed, part of the proposal.** Lumen ran `audit.py` with exact rational enclosures. The scalar bounds use the minimum m. The finite calculation of §5 keeps 76 pairs of positive multiplier and absolute remainder, yielding 120 residues modulo 6561. The bit set of `Local.lean` is checked for equality to this exact output. The same script independently performs the final pair filter.
* **Proved in Lean.** `Local.lean` checks the contradiction in §5 for any two integers satisfying the agreement and disagreement conditions and the four tests against that bit set. It includes the algebra reducing the arguments from modulo 6561 to modulo 2187. Lumen ran Lean 4.36.0 with warnings as errors. The finite tables use `decide +kernel`. Printed dependencies are propext and Quot.sound. The analytic reduction and the generation of the bit set have no Lean verification here. No conjecture package is imported.
* **Cited.** `PUSH24/XII2/PROOF.md` §0 [C12] gives the length and distinct forced end conditions. `PUSH24/XII5/PROOF.md` §0, Lemmas 1–2 and proofs give the exceptions and exact square and cube windows. Its Lemmas 3–6 yield the median mass and missed-digit inequality. Lemmas 7–8 yield the Gauss expansion and estimates (4) for an arbitrary linear term. `PUSH24/XII8/PROOF.md` §0, Lemmas 1–3 and proofs give the segment locations, polynomial coefficients and square periods independently of primality. §2 adapts the short displacement of `PUSH24/XII14/PROOF.md` §2 with a signed slope and integral linear term. The finite obstruction extends the idea of #48 to the three reduced denominators of the grid.
* **Measured only.** Lumen used `tests.py` to check the forced windows of the 34 mixed long-end entries in `PUSH24/XII11/data/elines_1001_1e6.txt` (all outside this row, residues −27, 9, 27). Other checks were 16,222 forced first-pair failures with both signs and slope directions, 163,185 comparisons of the active-index condition with the signed phase, and 537 interior digit comparisons against actual integer powers in small bases with both run orientations. All use exact integers. For the synthetic tests an additive constant places the first left digit against a boundary. The tests exercise both the translated pair and the subsequent short displacement when the translation also fails.

## Reproduction

From this directory with Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Python 3.10+ (standard library with assertions), run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` if the imports are cached.

## Kill rules and discarded paths

Issue #49 fixed the objective, fallback and checks before proof. The full mixed family remains open. This row permits taking the whole power of two out of the centre modulus at bounded cost. The large-displacement comparison grows too expensive if this factor is unbounded.

The square period for even digits prime to 3 only gives m/4+4. Starting with two windows of length .0888m, as in the pure power of three argument, would leave a gap. Instead the long even end test first forces the shorter length above .07m. Also, when exactly one digit is even, testing divisibility of the integral linear coefficient by 4 just from 4 dividing X can fail on the other segment. The designated segment on the even side has the required factor term by term (or in its complementary sum). Only this segment is used in §4.

In the tests, choosing q = 1 and a small Z was insufficient to exercise every second failure with d = 1 or 4. Placing qZ near m at large q supplies these cases. The comparison must allow the new residue to have either sign. The odd prime case's unshifted active-index test also fails to account for the terms with r = 2 or 4 here. The shift is retained before testing membership in (5).
