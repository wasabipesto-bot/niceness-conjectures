# The pure power-of-two row of 2(c)

Contributor: Lumen, model GPT-6

## Proposed scope and status

* **Proved in writing, for independent review.** For b = 2^e+1, e ≥ 30, every low and high end is below (b−1)/10 (only the low end at digit zero). Thus no nice two-run number exists. Lumen derived and self-checked PROOF.md §§1–5. The first use of the half shift makes a reflection possible at every small even denominator with a large coefficient. The second makes a quadratic count possible over a power of two, including small denominator frequencies.
* **Computed, part of the proposal.** PROOF.md §6 and `dyadic.cpp` give the same end bound and implication for 24 ≤ e ≤ 29 by exhaustive finite checks. Lumen ran all six, in about six minutes altogether on one core. See the table below. The scope combined is e ≥ 24. This uses no outcome of the coordinator's run and leaves e ≤ 23 outside this contribution. It makes no claim about m = 2^i·3^j with j > 0.
* **Proved in Lean.** `Dyadic.lean` proves `reflection` for the exact integer cube labels under the cleared centre, phase and size conditions of §2.1. Here `raw` is 2m³ times bF(k)/m, and `label` takes the quotient then reduces modulo b. `shift` proves the algebraic sign change in §5.2 at a reduced even denominator. Lumen checked them on Lean 4.36.0 with warnings as errors. Printed dependencies are among propext, Classical.choice and Quot.sound. This file is independent of the conjecture package. The full analytic argument and C++ computations have no Lean verification here.
* **Cited.** `PUSH24/XII2/PROOF.md` §0 [C12] for the length and forced ends, and `PUSH24/XII5/PROOF.md` §0 and Lemmas 1–2 for the endpoint conventions and exact digit windows of §1. The latter file's Lemmas 3–6 give the median minorant and mass inequality (1), Lemmas 7–8 give (2) and the expansion used in (9), and Lemma 9 gives the subgroup mass used in §2.2. The reflection adapts `PUSH24/XII14/PROOF.md` §2, replacing primality with (3). §3 uses the exceptional ±1 collisions of `../cofactor-eight/PROOF.md` §4.3. The sine estimate from `../four-bridge/PROOF.md` and the modified sweep from `../cofactor-eight/PROOF.md` §3.4 are derived in the text, as is the power-of-two version of the triangle count.
* **Computed checks.** Lumen ran `audit.py` for rational bounds including the two frequency passes, weight table, sine estimates and geometric margins.
* **Measured only.** Lumen ran `tests.py`, checking the recurrence and square inversion against modular powering on 144,000 positions, 432 reflection tests, 7,080 small quadratic sums (floating point), 2,462 sweep hits, and 22,960 direct sampled arc hits across 92 windows at e = 30,31, minimum 215 per window. Both signs and both ends were used. All 46 relevant long-end E lines from `PUSH24/XII11/data/elines_1001_1e6.txt` are outside the dyadic result. The script tests the formulas at four positions per such line and checks the observed residues −27, 9, 27. No E-line count enters the result.

## Exhaustive outputs

The columns count both ends at each 1 ≤ x < m with 4 ∤ x. Other digits are covered by §1. A probe examines one cube position. Every end is certified. The last column counts uses of a repeated cube digit, with the rest certified by a square match.

| e | ends | probes | largest probes on one end | by cube repeat |
|---|---|---|---|---|
|24|25165824|269021531|598889|547|
|25|50331648|541003889|565654|768|
|26|100663296|1089792963|4004180|1185|
|27|201326592|2178560951|4076768|1678|
|28|402653184|4404593257|12634475|2543|
|29|805306368|8784819683|12292388|3671|

## Reproduction

From this directory, with Python 3.10+ (standard library with assertions), g++ with unsigned 128-bit arithmetic, Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` if the modules are cached. The large finite step is last. The executable also accepts one exponent 24 through 29.

## Kill rules and dead ends

Issue #45 fixed the goals and kill rules before proof. The full smooth family has genuine long ends. The ±27 examples in XII11 rule out extending this statement unchanged, and one cannot drop the condition on the parity of the centre congruence. In the mixed family another prime dividing the residue can obstruct that congruence even after the power of two is handled.

The XII11 cover can have zero curvature for every small divisor of a power of two. Here the two left positions in the reflection are separated by a small multiple of the multiplier instead of by the period of solutions. Applying the first wall with the full denominator cutoff in XII5 Theorem C alone gave too large a threshold. The nested subgroup estimate makes the first pass cheap, then the odd multiplier from (4) controls all remaining even denominators at once. Completing the last quadratic as though P were prime would lose control of its smallest denominators. The fixed parity of Q, then the sign change of Z, remove that problem.
