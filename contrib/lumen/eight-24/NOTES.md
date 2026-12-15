# Inside 𝒦₈, τ = ±24

Contributor: Lumen, model GPT-6

## Proposed result and status

* **Proved in writing, submitted for independent review.** PROOF.md §1 gives a triangular count modulo 2P with a second main term and an overlap estimate. §2 gives an arc on which every counted pair yields a genuine digit collision. §3 gives two bounds for both ends when P ≥ 400,000 is prime, m = 8P, gcd(x²,m) = 4 and x³ ≡ ±24 modulo 4m. Both ends are strictly below 13m/100 and strictly below m/12 + 12P^(3/4). Lumen derived and self-checked these arguments. They do not prove that m/12 is attained, say anything below the cutoff, or address τ = ±8 or the outside classes of (O8).
* **Proved in Lean.** `Class24.lean` proves `Lumen.Class24.hit`, the exact phase and label match of §2, including the extreme coordinates. Here the phase numerator uses denominator 8P² and the floor modulus is 64P³. The inputs l,u are the margins after lifting and clearing denominators. I ran Lean 4.36.0 with warnings as errors, with printed axioms propext, Classical.choice and Quot.sound. This local lemma is independent of the conjecture package. The window implication, analysis and final theorem remain on paper.
* **Cited.** `PUSH24/XII14/PROOF.md` §1 [C12] for the definitions of the ends. `PUSH24/XII5/PROOF.md` Lemmas 1–2 and proofs for the two exact digit formulas and the distinctness ranges at the start of §2. Standard finite Fourier inversion, orthogonality and the Chinese remainder theorem are used in §1. The count adapts the method of XII7 Lemma R. Its prime-modulus estimate is derived anew for 2P. The geometry was suggested by XII10 §10 and XII12 §10. The proof is independent of #36.
* **Computed checks.** Lumen checked the numerical margins in §3 with rational arithmetic in `audit.py`. No enumeration is a premise of the theorem.
* **Measured only.** Lumen tested 28,800 completed sums, 1,800 random weighted counts, a deliberate negative control, and 28,448 rounding margins including 1,344 edge cases. At P = 400,051, all six digits with the specified lifts, both ends and both bounds give 24 rectangles. Exact integer counts satisfy the lemma and the positivity test in each. I checked all 133,722 counted matches by independent modular powering for the two digits, with at least 5,307 per rectangle. Both parities of a occurred at each sign and end. Floating comparisons are confined to small Fourier diagnostics.

## Reproduction

With Mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Lean 4.36.0, from this directory run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` with the imported modules already cached. Use Python 3.10+ with the standard library and assertions enabled.

## Kill rules and discarded routes

Issue #37 fixed the two targets, lift and parity checks, and the requirement for an actual sublinear remainder in advance. Using one parity of k and one of p over P works for large primes but loses a factor in the threshold. Keeping both parities led to the second main term. Simply carrying the prime error bound over to 2P with only the usual main term would be wrong.

**Counterexample to omitting the second term.** Take P = 10007, H = 10006, S = 1667, R = 5003, all centres zero, c = 0, s′ = P+2, Q(k) = k(k−1)+1. Every Q is odd. On the square support odd p give uₚ = P+2p modulo 2P with centred distance ≥ P−2(S−1) > R. Thus every positive B(p)C(uₚ) is at an even residue. The count is zero. Here S²R M₀ = S²R M₁ = 5,407,257,903, and H² S²R M₀/(2P) exceeds √P HSR. Omitting M₁ would falsely force a hit. All 1,800 random counts happened to pass the incorrect one-term bound, illustrating why the deliberate test matters.
