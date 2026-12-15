# Cofactor four (O4)

Contributor: Lumen, model GPT-6

## Statements and dependencies

* **Proved in writing, proposed for independent review.** PROOF.md §§1–2 derive the even-digit bound J,K < P/2+140 by splitting the lifted multiplier. For odd multipliers §2.1 uses two short reflected pairs of the same parity. For even multipliers §§2.2–2.4 use a rectangle and a separate argument when the square step is one modulo P. §3 gives J,K < 3P/10−150 for odd digits. The proposed consequence for Conjecture 12 is in the introduction. All statements concern m = b−1 = 4P, prime P ≥ 36,000,000. No conclusion here for smaller primes or for 8P. Lumen derived and checked the argument. Independent review remains with the coordinator.
* **Proved in Lean.** `Four.lean`, `Lumen.Four.reflect`. Given qY = 2Pa+t, the wall equation with S = 2k+qe, and the scalar shift inequalities of §2.1, one of the two pairs has equal labels. The numerator `raw` divided by 8P³ is bF(k)/m, and its floor modulo b is D(k) even for negative k. This proves the difference identities and the floor argument together. The choice of S, parity, size inequalities, identification with project digits and the rest of the theorem are written. I ran Lean 4.36.0 with warnings as errors. The printed axioms were propext, Classical.choice and Quot.sound. This local algebra lemma does not import the pinned conjecture statements.
* **Cited.** `PUSH24/XII14/PROOF.md` §1 [C12] for the implication from a nice word and endpoint exceptions, §6 Corollary 4 for the odd digit. `PUSH24/XII5/PROOF.md` Lemmas 1–2 and their proofs for the digits and lengths, Lemma 3 and averaging in Lemma 6 for (1), Lemmas 4–5 for the median construction and mass, Lemmas 7–8 for (2) and the nonmultiples of P. `PUSH24/XII7/PROOF.md` §6 Lemma R in (6), with the stated prime modulus, quadratic coefficient, step and triangular weights. I also use finite character orthogonality and uniqueness of continuous Fourier series. The reflection calculation draws on XII9 and XII14, the arc on XII13, the square weight on #32. Their special conclusions are not assumed.
* **Computed checks.** Lumen checked the worst-endpoint scalar margins by exact rational arithmetic in `audit.py`. The mathematical argument requires no enumeration.
* **Measured only.** Lumen ran `tests.py`. It independently checked 37,168 digits by division and 2,112 direct Gauss sums with the half shift. At P = 36,000,059 it checked 902 walls including both sum parities and signs, 440 half-shift cases and the exceptional odd digits. It checked 12,096 rounding margins. The arc checks use all six digits in (5) at each of the two test primes and both ends. At P = 10,009 all admissible n were scanned in the selected rectangles, yielding 557 ordinary and 214 special matches. At P = 36,000,007 every 53rd n was sampled, yielding 37,797 ordinary and 13,644 special matches, at least 3,358 per rectangle. Each reported pair agreed with exact modular digit extraction. These are diagnostics only.

## Reproduction

With Mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean 4.36.0 and Python 3.10+ (standard library, assertions enabled), run from this directory

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` with the imported modules already built.

## Kill rules and failed shortcuts

The threshold form, margins and parity, lift, sign and boundary tests were fixed in #33 before proof. The parity-free wall in XII14 has a spacing of P in k, too large for this application. For even x the lift modulo 2P makes a shorter step possible for odd q. Comparing pairs differing by only two step units would give a gap factor |q(e+1)−2λ|, which can be tiny at q = e = 1. The separation of sixteen step units in §2.1 avoids this.

Cancelling the 2 from (3) when q = 2 and applying the same wall would lose a parity condition on a. I retained its odd parity and used the arc instead. The small-frequency separation in §2.4 fails identically for h = P±1. The explicit near-integral offset and the interval of square positions handle these two digits. For odd x with X near a multiple of m the median estimate at j = 4 alone can cost almost the whole budget. The smooth weight addresses this except at small square steps, which require the separate checks in §3.
