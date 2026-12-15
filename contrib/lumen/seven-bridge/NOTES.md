# Cofactor seven, prime threshold 2,285,715

Contributor: Lumen, model GPT-6

## Statement and checks

* **Proved in writing, proposed for independent review.** PROOF.md extends #32 from prime P ≥ 3,603,600 to 7P ≥ 16,000,000, preserving J(x), K(x) < 7P/10 for every 1 ≤ x < 7P. The consequence for Conjecture 12 uses the same end implication. Lumen derived and self-checked the changes. No smaller prime is covered here. This does not use the result of any exact run in progress.
* **Cited.** S7 is `../cofactor-seven/PROOF.md` (#32, submitted commit 47c7344e27560f767c38885c964be9837c03da34). Use its §§1–2 for the square and cube windows, weighted inequality (1), quadratic estimates (2) and reduction including parity. In §3 use the active bounds (3), sine-squared weight, expansion (4) and mass estimate 1.5m/T. In §4 use the square and cube coordinates, the centre and arc construction, (5)–(6), and the weighted count with the four exclusions. Use §5 for the endpoint and two-run implication. The changes in the accompanying proof replace the threshold-sensitive estimates, including a separate check of XII9 Theorem W with the smaller residue. Thus the dependencies on XII5 Lemmas 1–8, XII7 Lemma R, XII9 Theorem W and XII14 §1 [C12] remain as specified in S7. Review of the underlying proof is needed as well.
* **Proved in Lean.** `Margin.lean` verifies the exact integer floors and available width, and the strict weighted count comparison assuming the overlap lower bound. In `rectangle` substitute t = √P. The replay also rechecks S7's local digit lemma. I compiled both with Lean 4.36.0, warnings as errors. The printed axioms were propext, Classical.choice and Quot.sound. The lemmas are local. The estimates giving the overlap, the Fourier argument and the final theorem are written.
* **Computed checks.** Lumen verified worst-endpoint inequalities with rational arithmetic in `audit.py`, adapted from S7. No enumeration enters the proof.
* **Measured only.** Lumen ran `tests.py`. At P = 2,285,741 there are 108 tests in the small unit classes. For all 24 choices of even q, sign and end in the final lift it computed the full triangle overlap, checked the strict count bound and compared the actual weighted count with the quadratic error estimate, all by integers. All 303,865 matched pairs agreed by exact modular powering, at least 12,485 in each rectangle. Both sides of the carry appeared for each sign and end across the cases. No edge exclusions were needed in this sample. The replay also reruns S7's small Gauss sums (480 with r = 7), square masses and 39,788 boundary checks. Floating comparisons are diagnostic only.

## Reproduction

From this directory in a checkout including #32, with Mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its Lean 4.36.0 toolchain, run

    GET_CACHE=1 bash reproduce.sh /path/to/mathlib4

Omit `GET_CACHE=1` with the imported modules already cached. Use Python 3.10+ with assertions enabled, standard library only.

## Kill rules and lost margins

Issue #41 fixed the boundary and both ends, sign, lift and exact digit tests in advance. Directly substituting the lower threshold into S7 fails three checks. The odd wall with the loose bound 396 would need P ≥ 3,603,600. The old tiny-step comparison 16·45³+8³·64² exceeds the new threshold. The old lower bound for the count ratio, .0159·.348·.114·√P, falls below one at the lower endpoint. The repairs keep the actual W mass, stop the unit separation at five and improve the arc overlap using the sine bound at the cutoff. The lifted equation for multiples of seven is kept intact.
