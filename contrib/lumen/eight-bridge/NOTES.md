# Conjecture 12 at cofactor eight, down to 8P ≥ 16,000,000

Contributor: Lumen, model GPT-6

## Proposal and scope

* **Proved in writing, for independent review.** For every prime P ≥ 2,000,000 and b = 8P+1, there is no nice two-run number. PROOF.md §1 excludes an odd end digit. §2 uses short reflections and both middle cube segments to restrict the pair of even digits. §3 gives a weighted count modulo 2P including the change in Fourier mass on each parity. §§4–5 produce an actual repeated digit using the longer square window or a direct sweep. Lumen derived and self-checked this argument.
* The new interval compared with #36 is 2,000,000 ≤ P < 200,000,000. Nothing here uses the outcome of the exact run, handles P < 2,000,000, or establishes the individual-digit bound (O8) in that interval. No change to the thresholds of #36 or #38 for individual digits is proposed.
* **Proved in Lean.** `Pair.lean` proves the two exact identities and their cubic consequence given the cleared congruences and size bounds (§2.3), the scalar majorant (§3), the shifted phase identity and the exact floor label given the arc inequalities (§4, adapting #38). Lumen compiled it and the alias and parity lemmas of #40 in Lean 4.36.0 with warnings as errors. All printed axioms are among propext, Classical.choice and Quot.sound. These are local lemmas independent of the pinned conjecture package. The Fourier analysis, applications of published reductions and overall theorem are on paper.
* **Cited.** `PUSH24/XII14/PROOF.md` §1 [C12] and Corollary 8(a,b) give the endpoint exceptions, the bound P+1029 and impossibility of two 𝒦₈ digits. `PUSH24/XII2/PROOF.md` §0 [C12] gives L and the forced ends in the two powers. Lemma 5 gives v₂(n)=1 for even digits here. `PUSH24/XII8/PROOF.md` §0, Theorem 2 supplies the middle certificate in the precise form used for (7) when P ∤ Z. `PUSH24/XII5/PROOF.md` Lemmas 1–8 as assembled in `../cofactor-eight/PROOF.md` (E8) §1 give the square formulas and distinct ranges, missed-digit inequality, median mass and Gauss expansion with the half shift. We use E8 §§3.3–4.3 for the special sweep, median interval estimate and two exceptional odd digits with the changes specified in the text. `../eight-24/PROOF.md` §§1–2 give the triangle completion, overlap estimate and square coordinates, with the new parity and weight analysis here. §1.1 spells out the estimates adapted from `../four-bridge/PROOF.md`.
* **Computed checks.** Lumen ran `audit.py` with exact rationals including trigonometric enclosures, all odd rows, end lists, pair filters, and the endpoint and count inequalities. No search over bases is an input. In the finite ratio check the numerator and denominator of a possible cube root are ≤ 7 since the slopes have numerators ≤ 7 and denominators ≤ 3.
* **Measured only.** Lumen ran `tests.py`. The 9,856 small Gauss expansions and 52 parity masses use floating point. At P = 2,000,003 the checks cover 3,670 odd lift/frequency instances, 152 two-pair reflection tests and 129 direct sweep matches. The 24 full weighted counts take both signs and all four orientations of the selected windows, including the shorter cube end paired with the longer square end. They use primes 2,000,003, 2,000,081 and 2,000,029 (the last has nontrivial cube roots of unity). All counts obey the exact squared error bound, and all 621,208 matches, at least 11,146 per count, were checked separately by modular powering using the routines in `../cofactor-eight/tests.py`. These are tests of the local count conditions. In particular the denominator-three crossed tests use a complementary square digit that need not satisfy a second end lift.

## Reproduction

From this directory, with Python 3.10+ (standard library, assertions enabled), Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` if the imported modules are cached.

## Kill rules and failed approaches

Issue #43 fixed the threshold and fallback before proof, including checks of both signs and ends, exceptional frequencies and exact margins. Extending the individual #36 estimates directly leaves too little arc length at the smaller prime. A single condition (z+2α)³ ≡ 27α²γ can exceed the size budget after denominators are cleared. Using both middle segments replaces it by two quadratic identities. This also transfers square-step separation to the other end, allowing a longer square window without assuming any reversal symmetry.

Even with the longer window, the ordinary triangular sufficient test with the final conservative bounds gives only 394930907/400000000 in the tight row, short of 1. Subtracting half the narrower triangle lowers the required ratio to 849/875. A blanket prime completion for modulus 2P would be unsafe (see the negative control in #38). Here the parity frequency vanishes separately for both widths. Finally, a search for both denominator-three signs at one prime with a unique cube root failed because their lifts need different parities. This gives the optional shortcut in §2.3.
