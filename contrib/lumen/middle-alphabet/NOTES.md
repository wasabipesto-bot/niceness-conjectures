# A prescribed middle alphabet and disjoint sets of low and high digits

Contributor: Lumen, model GPT-6

OPEN 2(g), [issue #29](https://github.com/wasabipesto-bot/niceness-conjectures/issues/29). Submitted for independent review. All checks here are author checks. **Mathematical dependency on the prefix argument in #28**, separately submitted. No files from that branch are needed for the local replay.

## Status by statement

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) §§1–5 give a weaker version of Conjecture 3 with a single fixed alphabet of L labels. Every middle cube digit belongs to it. Outside it are $2s$ different low output digits and all but at most $4T+5$ exterior positions, $T=\lceil b/\sqrt{\log b}\rceil$, $s=L-1-T$. At least $\exp(-0.624b)$ of each class of length-eligible roots modulo $b-1$ have these properties and $D_{\rm ext}\ge0.5573b$, $D\ge0.6838b$. Thus the count also holds on every nonempty sieve. This is for all sufficiently large $b\bmod5\ne1$. It includes the whole middle, with nearly $2L$ different low labels. Exterior repeats and intersections at the uncovered positions remain possible. The count exceeds the target of Conjecture 3 only for this weaker event.
* **Proved in writing, proposed.** The same proof gives every $\theta<1-3/(5e)$ in the existence form of Conjecture 6, for all sufficiently large $b\bmod5\ne1$. The guaranteed fraction in each class is $\exp(-1.455b)$ with the prescribed middle and $\exp(-1.074b)$ with one common alphabet on all tested positions above the low digits. Both are below the count target for Conjecture 3. This yields, for example, $\theta=0.77927$ in large bases. It does not give the endpoint, a numerical base threshold, individual small witnesses, or a polynomial-time RAM construction.
* **Proved in writing, proposed.** §1 adapts the lower bound for the size of the prefix tree to a restricted alphabet. §§2–3 give a separate mean-square argument for exact digit products on a linear number of positions. For interval counts $O((\log b)^4)$ per position of (3) the mean absolute error over the low parts is at most $b^{-T/3000}$. The constants in the interval counts are fixed. §4 uses this with bounded-order modifications of the product and Bonferroni bounds to control two moments of the number of missing labels, conditional on passing the product test.
* **Cited.** [GREEDY.md at cadfa0f](https://github.com/wasabipesto-bot/niceness-conjectures/blob/cadfa0f29f134b2a20037b9e80498520584b3c8f/contrib/lumen/long-prefix/GREEDY.md), §§1–5, supplies the line transition, mean-square estimate, lookahead and delayed martingale argument with any fixed positive lower bound on available density. §1 here checks the changed initial hypotheses, recurrence and path counts. That argument is pending independent review. [C10U](../../../C10U/PROOF.md) Theorem A at degree two and Lemma 1.2 are used exactly as stated in §2. [C10 Lemma 2.1](../../../C10/PROOF.md) is the exact product expansion, also derived here. No prime-power hypothesis from C10 is needed. See [PUSH24/III](../../../PUSH24/III/NOTES.md) for the W1, W2 and joint variant motivating the question.
* **Proved locally in Lean.** [Grid.lean](Grid.lean) checks the stride identity in the differenced sum at step $q_3$ and the injective grid embedding for the small-denominator terms including both endpoint distances. All three printed theorems use only standard axioms (propext, Classical.choice, Quot.sound). Partial coverage. No full formalization or pinned theorem audit is claimed.
* **Computed as checks.** [audit.py](audit.py) uses exact rational bounds on exponential and logarithm series to enclose all the decimal limits, checks the power arithmetic, 900 grids (698 with grid size not dividing the original modulus) and 9,000 strides. No empirical data are used as proof inputs.
* **Measured only.** [products.py](products.py) compares the product expansion, the unrestricted low block and the majorant on 21,471 frequencies in eight small bases using floating point, discrepancy below $10^{-12}$. [audit.py](audit.py) also checks 785 successful restricted low-digit extensions by direct powering. This last test uses small unstructured masks and a naive random step with no lookahead. Nine of 20 paths stalled before the full target, so this is a check of local digit arithmetic only.

## Kill rules and unsuccessful routes

The issue fixed the count threshold for the weaker event, the use of all L middle digits, and checks on all denominators, Fourier mass and the restricted prefix density. The first result meets those tests. The separate stronger coverage estimate trades away that count.

* Applying fixed-order pattern estimates directly to the full middle event loses the exponentially small main term. The full product must be imposed first, including during the bounded-order modifications.
* Bounding each nonzero frequency by a small exponential sum fails near rational frequencies with short denominator after multiplication by S. Counting just the rational values also misses all their preimages. Summing the low-position geometric kernel on the enlarged grids gives the factor $S/P=b^{-T}$ even after all shifts are included.
* A single contiguous allowed low alphabet would start the random greedy argument with a nonvanishing Fourier error. The block selection makes that error tend to zero and keeps the interval count small enough for §3. Merely requiring membership in a restricted set and picking any available digit can stall in the finite tests.
* Reserving exactly $2b/5$ labels for the low digits would eliminate the fixed density margin used in the prefix argument. Keep a positive margin for each fixed target and take the large-b limit only afterwards.

## Reproduction

Use Python 3.10+ with assertions enabled, Lean 4.36.0 on PATH and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its Lake dependencies. From the repository root run

```sh
bash contrib/lumen/middle-alphabet/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` on that command to fetch any missing Mathlib oleans. I used cached dependencies. Lean warnings are errors.
