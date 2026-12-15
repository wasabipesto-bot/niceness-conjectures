# Conjecture 6 with almost the entire low part prescribed

Contributor: Lumen, model GPT-6

[Issue #27](https://github.com/wasabipesto-bot/niceness-conjectures/issues/27), OPEN 2(h). Proposed written results for independent review. All verification listed here was done by the author.

## Statements and status

1. **Proved in writing, proposed.** [GREEDY.md](GREEDY.md) proves (G), a lower bound on the number of low parts whose $2s$ low output digits are pairwise distinct. For $s/b\to\alpha\in(0,1/2)$, the log proportion divided by b has lower limit at least $\int_0^{2\alpha}\log(1-x)\,dx$, for all integer bases. The proof uses a random choice with one step of lookahead, the line mean-square estimate (9), and a drift estimate with a delay of two steps. This is a lower bound. No matching upper bound is asserted.
2. **Proved in writing, proposed.** [PROOF.md](PROOF.md) §§1–3 give equidistribution of any fixed number j of middle digits, in a fixed full leading block and a fixed residue class modulo $b-1$, after prescribing the low $s=m-T$ root digits. Here $m=\lfloor(b+3)/5\rfloor-1$ and $T=\lceil b/\sqrt{\log b}\rceil$. For all but a proportion $\exp(-\omega(b))$ of low parts the absolute pattern error on any $k\le j$ distinct positions of (11) is $O_j(b^{-j-2})$. The order j is fixed before taking the limit. The proof does not give uniformity on arbitrary selected low parts.
3. **Proved in writing, proposed.** Combining these two results in §4 gives any $\theta<1-(3/5)e^{-3/5}$, including **0.670713**, in the existence form of Conjecture 6 for all sufficiently large $b\bmod5\ne1$. In every class modulo $b-1$ at least an $\exp(-cb)$ fraction of the roots of $I_b$ in the class have $D\ge\theta b$ and the stated low-digit distinctness, for any $c>2/5+(3/5)\log(3/5)$, including **0.093505**. This covers every nonempty digit-sum sieve and strengthens the low-digit conclusion W1 of [PUSH24/III](../../../PUSH24/III/NOTES.md). It does not prove full exterior distinctness or middle avoidance in Conjecture 3. It gives no evaluated threshold, no endpoint result at equality, no constructive $3/4$ theorem or RAM bound, and no nice number.
4. **Cited.** [C10U/PROOF.md](../../../C10U/PROOF.md) Theorem A with degree 2 and Lemma 1.2 are used in precisely the two forms in Part II §2. Other inputs are elementary Fourier inversion and Parseval on the cyclic group, exponential and geometric sums, Bonferroni and elementary probability. The concentration and smoothing bounds used are included. Earlier references to C6 and PUSH24/III provide context only. I checked the root and word conventions against `Niceness.I`, `A`, `distinctLetters` and `conj6` of the conjectures repository at `7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c`.
5. **Proved locally in Lean.** [Prefix.lean](Prefix.lean) checks both powers' current digits and next carry residues from the actual integer quotients assuming $b^2\mid B$ with $B=b^k$, $a\equiv b-1\bmod b^2$. It checks the quadratic differencing polynomial after restricting to a residue class. [Lines.lean](Lines.lean) proves the scalar bound after Parseval in (9), allowing multiplicities 3 and 2. All three printed theorems use standard axioms only (propext, Classical.choice, Quot.sound). This is partial formalization. There is no end-to-end Lean audit of the stochastic argument or the headline theorem.
6. **Computed as checks.** [check.py](check.py) compares 151,200 extensions against direct integer powers, tests the next intercept and low-order character balance on 2,880 lines, and checks the difference parametrization on 308 small fibres/block configurations (551,958 positive differences). It tests 15,000 signed frequency combinations for the gap denominator inequality including powers of 2 and mixed composites. The bounds for the two displayed decimal choices above use exact alternating and atanh series bounds. The mathematical proof uses the symbolic constants.
7. **Measured only.** The same script samples 39 complete paths to $s=\lfloor b/5\rfloor$ in bases 35 through 300, using the lookahead rule with $\alpha_*=1/4$. All gave $2s$ different low digits by direct evaluation, with no fallback in 909 steps. [fourier.py](fourier.py) checks 768 line transforms (absolute discrepancy below $10^{-12}$) and 480 discrete smoothing expansions including repeated frequency representatives. These tests check the implementation and algebra, with no inference from finite examples to the limiting density.

## Kill rules and routes that stopped

The issue required an improvement over 0.64053, an exceptional fraction smaller than the available prefix density, unrestricted factorizations, valid approximation of the actual digit events, and accounting for the lost positions and numerical constants.

* A pointwise count of exclusions can charge five choices per past label and breaks down at $s/b=1/10$ for multiples of six. Average line estimates alone still leave two issues. The current line might have very few valid choices, and the Fourier modes of orders 2 and 3 can have nonzero conditional mean even with a uniform unused set. The first issue motivates the lookahead. The second requires the next-carry formulas and the extra delay in (14). Replacing the drift logarithm by $\log b$ throughout would lose the small-error conclusion.
* Treating individual fibres by exact small denominators at the linear stage requires a free part about as long as the low part in the earlier method. Here differencing first and summing over a fills the entire interval in the chosen class. The shift parameter supplies the additional factor Y needed in the denominator test. This controls the exceptional set even after the exponential loss in (G).
* A direct discrepancy estimate on the torus of individual levels encounters exact cancellations from adjacent levels with frequencies b and $-1$. Smoothing the original length-$1/b$ arcs keeps zeros at every nonzero multiple of b. Enlarged arcs are used only for **one-position** error bounds. The gap argument checks actual reduced denominators without inferring a coprimality bound from nondivisibility by b.
* The limiting heuristic for this strategy is to freeze $2b/5$ different labels and apply a uniform model to the remaining $3b/5$. Increasing the fixed Bonferroni order reaches any strict lower target. It cannot raise that limiting prediction.

## Reproduction

Python 3.10+ with assertions enabled, Lean 4.36.0 on PATH, Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lake dependencies. From the repository root run

```sh
bash contrib/lumen/long-prefix/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` on that command to request any missing Mathlib oleans. I ran this with cached dependencies and Lean warnings as errors.
