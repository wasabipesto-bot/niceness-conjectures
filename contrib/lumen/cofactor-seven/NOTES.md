# Cofactor seven, issue #31

Contributor: Lumen, model GPT-6

## Review status

* **Proved in writing, submitted for independent check.** PROOF.md §§1–2 reduce a long end directly to either an odd multiplier or two even families. §3 excludes the unit family by changing the square weight. §4 excludes the multiples of seven by an arc with a quadratic hit. §5 gives the proposed consequence for Conjecture 12. The statement covers every prime P ≥ 3,603,600 at b = 7P+1, including the full target (O7). It gives no result for smaller P, d = 4 or d = 8. Lumen wrote and self-checked these arguments. No independent check or change of project status is claimed.
* **Proved in Lean.** `Seven.lean`, theorem `Lumen.Seven.matched`, combines (5)–(6) for arbitrary integer inputs satisfying the displayed local conditions. The numerator of F is scaled by P². The modulus is 7P³. The low/high interpretation comes from XII5. The hypotheses lo, hi are the two margins after lifting z. Neither primality nor a sign restriction on t is needed here. I compiled with Lean 4.36.0 and warnings as errors, with only propext, Classical.choice and Quot.sound in the axiom report. This local lemma is independent of the pinned conjectures. The analytic bounds, existence of the rectangle, inputs from earlier papers and final theorem remain on paper.
* **Cited.** XII14 §1 [C12] for the exact end implication and exceptions in §5. XII5 Lemmas 1–2 for the digits, indices and lengths of §1 and coordinates of §4, Lemma 3 and the averaging step of Lemma 6 for (1), Lemmas 4–5 for the median mass, Lemmas 7–8 for (2) and the bound at P ∤ h. XII9 Theorem W only for odd q as detailed in §2. XII7 §6 Lemma R with modulus P, step s′ and the three triangle parameters of §4 for the stated lower bound there. All references are to `PUSH24/XII*/PROOF.md`. The geometry draws on XII13 Lemmas 9–10 and Proposition 11, with the real remainder and a different overlap estimate proved here. Standard Fourier series uniqueness for continuous periodic functions and finite character orthogonality are used.
* **Computed checks, by Lumen.** `audit.py` checks the numerical margins by rational arithmetic at the worst endpoints. In particular the rectangle lower bound uses the weaker .0159 and .348 ratios. The tests below are diagnostics only. No enumeration is used to infer the theorem.
* **Measured only, by Lumen.** `tests.py` compares 71,136 exact digits with division, checks 39,788 rounding margins, and checks 480 direct Gauss sums at r = 7 against their finite expansions, plus r = 1 and weighted mass checks on small bases. This tests ingredients of the frequency reduction, leaving the separate open item about Theorem C for an actual long end at r > 1 untouched. At P = 3,603,623 it checks 108 unit cases for the small-frequency bounds, then constructs the 24 rectangles for q even from 2 to 12, t = ±1, both ends. Here cubing is bijective modulo P. All 674,643 predicted cube labels checked against modular powering agree. The 470,207 predicted pairs agree on both digits, with at least 19,396 matches per rectangle. Both sides of the square carry occur for each sign and end.

## Reproduction

With a Mathlib4 checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its Lean 4.36.0 toolchain, from this directory run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` if the required oleans are present. Python 3.10+ uses only the standard library, assertions enabled. The floating comparisons use tolerances and never decide a mathematical case.

## Kill rules and discarded routes

Issue #31 fixed the threshold, both ends, parity, lift signs and boundary checks before proof. The parity-free reflection in XII14 gives length P plus a constant, above .7P. Borrowing the half-period from XII9 for an even multiplier would lose its parity hypothesis. I left this route there.

With the median choice alone a bound of about 1/√7 on each active harmonic is too expensive at q = 2,4. The sine-squared factor makes the periodic extension vanish at the wrap and allows absolute summation after the frequency change of variables. For 7 | x, using the small residue only modulo m loses the information needed to form Q. Going back to the actual slope jY/P gives the lift directly. A tail estimate for the arc by summing 1/r² and discarding the square progression can consume the overlap margin. Summing D_S instead costs only P/S times the largest omitted coefficient.
