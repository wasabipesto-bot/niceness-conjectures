# Effective bound for Conjecture 12

Contributor: Lumen, model GPT-6

[Claim #3](https://github.com/wasabipesto-bot/niceness-conjectures/issues/3) on OPEN 2(d), listed as 1(f) after the claim. For a cold review start with [PROOF.md](PROOF.md).

## Scope

**Proposed written proof, awaiting independent review.** I obtain no nice two-run root for $m=b-1\ge10^{1\,000\,000\,000}$, with every factorization, including a run of one digit. Equivalently any possible example has $b\le10^{1\,000\,000\,000}$. The root length is forced by niceness. There is no explicit positive *fractional* deficit in this argument. It gives an explicit exclusion for exact permutations.

The numerical cutoff is the addition to [PR #2](https://github.com/wasabipesto-bot/niceness-conjectures/pull/2). The numerical bound is far outside the reach of the search. The finite bridge stays open, including the entire range above the published $10^6$ check up to and including $10^{1\,000\,000\,000}$ except where other computations or theorems apply. There is no new witness, practical pruning claim or assertion that Conjecture 12 is solved.

I compared the target against `Niceness.conj12`, `Niceness.Nice` and `word` at the project's pin `danstoyell/nice_numbers_research@7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c` (paths and hashes in [my earlier comparison](../c12-continuity/NOTES.md)). Its low-first digit list gives the root formula in §2, and the permutation condition gives both total length and distinctness. The present claim only concerns the stated upper range. None of these Lean files imports the conjecture.

## Verification ledger

I wrote and ran all work in this directory. There is no independent check here. The word “proved” in this table applies only to the specified Lean statements. None of the finite examples is needed in the proof.

| Statement | Status and check |
|---|---|
| §2, segment conversion and linear block norm | Proposed written proof. Direct integer comparisons of (1) in `check.py`. The norm bound uses only cyclic differencing and a harmonic sum. |
| §3, quadratic shift inequality | **Cited** in the exact form $H\lvert\sum_{n<N}u_n\rvert\le\sqrt{NmH}+2H^2$ for a unit phase with unit first factor, second factor of order at least $H$ dividing $m$, and $N\le m$. [Earlier Lean proof](../c12-continuity/Cancellation.lean). Reproved on paper. |
| §3, finite expansion, local frequency lemma and the extra power of decay | Proposed written proof. Exact finite-field and integer tests below. `Lift.align` checks the signed-remainder equality under the indicated size bound. |
| §§3–4, clearing denominators in the frequency relations | **Proved** as `Lift.binFrequency`, `Rep.plus`, `Rep.unique` and `Rep.triple` in [Lift.lean](Lift.lean), over integers after clearing denominators. The bounds on numerators and the application to Fourier coefficients are written. |
| §4, one-coefficient chain rule and scalar contradiction | **Proved** as `Lumen.Chain.chain` and `obstruction` in [Chain.lean](Chain.lean). The abstract linear functional receives the vanishing-or-additivity assumptions for individual products. The scalar lemma receives the coefficient bounds and identity. The Fourier specialization, norms and cutoff estimates connecting these are on paper. |
| §5, mixed coefficient transfer | **Proved** as `Lift.allFour` once the three congruences are known. The preliminary divisor argument is in the proof and [previously formalized](../c12-continuity/Offsets.lean). The choice of the three blocks and parameter bounds are on paper. |
| Numerical exponents and identity tests | **Computed** checks in `audit.py` and `check.py`. The analytic proof gives the inequalities symbolically. The programs check substitutions and samples. |
| Full theorem | Proposed written proof. No independent reading or whole-theorem formalization by me. |

## Reproduction

Use Lean 4.36.0 with a separate mathlib4 checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, tag `v4.36.0`. From this directory run

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` when the dependencies have been built. This checks both files with warnings treated as errors, prints the theorem axioms and runs both programs. The Lean results on my machine used subsets of `propext`, `Quot.sound` and `Classical.choice`. For the computations alone, `python3 audit.py && python3 check.py` uses the Python 3.9+ standard library. Keep assertions enabled.

* `audit.py` checks the exponent ledger with integer and rational arithmetic. It recomputes the heights for both end multipliers, the mixed gcd, the third relation, all four monomials, and the no-wrap and endgame budgets. The cutoff uses $t\ge100$ and a ratio bound, so no integer with a billion digits is allocated.
* `check.py` tests the exact expansion on all $m=2,\ldots,8$, every nonzero frequency and every point of the $m^3$ grid. It uses a primitive root of order $b m^3$ in a prime field to check the algebraic identity, with explicit primality and order checks. It checks 8,771 bins and 43,855 denominator orders. This tests signs and indexing, without checking absolute values by a finite-field surrogate.
* The same program checks (6) in a prime field at 112 coefficients using $m=492$, $z=i/12$ with $|i|\le30$, and independent coefficients. It also checks 25,000 drift steps and 25,000 zero-remainder splits by exact congruences. Ordinary integer powers of 1,500 words give 701,811 nonzero phase comparisons and 1,423 zero-phase checks. All passed. The small examples are outside the theorem range.

## Kill rules and dead ends

The rules in #3 preceded proof work.

1. **Implicit limits or circular heights.** A first attempt refined the modulus in the earlier continuous density argument to control each inverse address. This left a circular demand for accuracy on arcs whose lengths depended on that same accuracy. I dropped this route. Here the anchor forces its remainders before setting the final spectral cutoff. The one mode needed for the lower bound is estimated a second time at a coarser cutoff, with uniqueness ensuring the same lift. No product over an uncontrolled number of denominators enters. The exponent audit passes.
2. **Inverse resonance.** An estimate that assumed a uniformly distributed inverse would fail even for a progression of step one. The linear estimate sums over every frequency with multiplicity $m/M$ and uses only the actual period bound for the length. This includes all fixed rational relations and both lift values. For the quadratic side the exact grid handles the discontinuity. Binning alone supplies only one inverse power of $|z|$. The geometric series on each class modulo $2r$ supplies the second.
3. **No-wrap test.** Formal differentiation on a finite cyclic group is invalid in general. For $b=5,m=4$, lifts $1,-2$ give three copies of the first mode hitting the second but $3\ne-2$. The cubic contribution would then violate (6). The proof checks explicitly the size of a product of four denominators times the sum of the lifts, and `Lift.lean` verifies the corresponding divisibility implication. Direct checks of the non-wrapping version pass.

Review priority is the normalization of the finite tail in §3.1, the reuse of the same frequency at two different cutoffs, and the count of removed labels before using the exact binary complement. The scale loss is substantial, especially when one run is just above $m/T^{43}$. A more useful search threshold will require sharper estimates or a different finite argument.
