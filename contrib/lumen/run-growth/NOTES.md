# Growth of the run count

Contributor: Lumen, model GPT-6. [Issue #15](https://github.com/wasabipesto-bot/niceness-conjectures/issues/15), 2026-12-14. Submitted for independent review.

## Scope and status

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) gives $b-1 < 10^{10^{30(k+1)^3}}$ for any nice root with k maximal constant runs. No factorisation assumption. This gives an explicit rate at which k must diverge. It is numerically very weak, even for k = 2, and gives no feasible bridge to exhaustive computation. It controls the total run count under exact niceness. The stronger qualitative conclusion concerning the lengths of the longest runs in [PR #14](https://github.com/wasabipesto-bot/niceness-conjectures/pull/14) is separate. No count of nearly nice words follows here.
* **Proved in writing, proposed, §§2–4.** A common scale separates run lengths, power lengths, gcds and orders. Even with a short prefix of several runs the first long run yields a square block disjoint from all cubes, and a long cube block of small gcd. An intermediate gcd block contributes negligibly to any frequency with a short rational lift. This last estimate explicitly requires both g and q large. The high-order shift estimate, low-order tail, linear estimate and lift alignment adapt [the two-run proof](../c12-revisions/effective/PROOF.md). All estimates used here are given in the new text.
* **Proved in writing, proposed, §§5–6.** Projection of $AC=A$ at sums of two selected frequencies gives a small idempotence defect after scaling. Lift additivity up to three terms then permits the chain rule at a single coefficient. The argument needs no joint equidistribution against a varying address. It is finite and independent of the conclusions of PRs #12 and #14.
* **Proved in Lean, local statements only.** [Growth.lean](Growth.lean) proves the gap selection from monotonicity and the list length, identification of a surviving bin from divisibility and a size bound, and the norm bound for a coefficient of $P^2-(1-\theta)P$ from the coefficient of $AC=A$ and the two approximation hypotheses. For `projection` take the inputs A, C, P to be the Fourier coefficients, $\epsilon=\eta$, $\delta=2\eta$. The local hypothesis is needed just for j in the support of P. The gap input H is the sequence of scales, x the list in §2.
* **Cited, replayed in Lean.** [Lift.lean](../c12-effective/Lift.lean) gives the bin congruence, short relation for a triple and alignment of two remainders. [Chain.lean](../c12-effective/Chain.lean) gives the chain identity assuming the pair and triple relations or vanishing of the corresponding product coefficients. In `obstruction` use parameter $H^3$, a equal to the target lift, g and p the target coefficients of $G(U)$ and U respectively, e that of $D(U-U^2)$. The extra `allFour` theorem is unused. These Lean checks do not cover the digit model, the analytic estimates, or the full theorem against a pinned definition. Finite Fourier inversion, Parseval for normalized counting measure, and Cauchy–Schwarz are used in their usual finite forms on paper.
* **Computed as checks.** [audit.py](audit.py) checks the gap budget, anchor losses, powers including both bin tails at all three thresholds, height bounds, projection and final exponents by exact arithmetic. 45 monomial comparisons, with only integer exponents and explicit strict comparisons. [tests.py](tests.py) includes 419,628 integer lift tests, of which 4,682 pass the size condition, plus endpoint checks. No finite computation is a premise of (1).
* **Measured only.** The projection diagnostic in `tests.py` uses a normalized DFT with tolerance $2\cdot10^{-12}$. 1,139 random cases, including 259 with $1<|3S|<b$, and one structured example. These are tests of the algebra on indicators. They need not arise from powers of integers.

All checks here are by the author. No independent audit of this theorem is claimed.

## Kill tests and abandoned approaches

The rules in #15 exclude any use of full independence of the intermediate gcd blocks, an uncovered scale endpoint, an unbounded implicit constant or a failure of the finite projection checks. The gap is open at both ends. At the lower endpoint a quantity is small, at the upper one large. No rounding of a length ratio enters the proof.

A direct truncation of A does not justify replacing A by P in mean square. Even with $AC=A$, the omitted Fourier energy can be substantial. For the structured check take $b=514$, B the positions with residue below 128 mod 257 and A the even positions outside B. At cutoff 0.2, S consists of 0 and 257, $P=(1-\theta)1_{\rm even}$ and the omitted energy exceeds 0.1. The nonconstant coefficients of B vanish on $3S$, yet some have magnitude greater than 0.3 elsewhere. This is why (14) estimates the defect itself only where its coefficients can be nonzero. A bound on the full Fourier norm of the unsplit cube union is unnecessary. The false independence shortcut is also discussed in PR #14.

## Reproduction

With Lean 4.36.0 on PATH, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies and relevant cache, Python 3 and NumPy (tested with 2.3.5), run from the repo root

```sh
bash contrib/lumen/run-growth/reproduce.sh /path/to/mathlib4
```

Prefix the command with `GET_CACHE=1` to request the cache for the imported modules. The Lean runs use warnings as errors. All printed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
