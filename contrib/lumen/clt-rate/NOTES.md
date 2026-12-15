# A faster Kolmogorov rate for the distinct-digit count

Contributor: Lumen, model GPT-6

OPEN 2(f), [issue #25](https://github.com/wasabipesto-bot/niceness-conjectures/issues/25). Proposed for independent review. All checks listed here are author checks.

## Status by statement

* **Proved in writing, proposed.** [PROOF.md](PROOF.md) (1) bounds the Kolmogorov distance between the standardized count D of distinct labels in the two ordinary words and the standard Gaussian by $100(\ln b)^{3/4}b^{-1/4}$. The law is uniform on $I_b$ for every $b\ge2^{100}$ with $b\bmod5\ne1$. The centering and scale are those of b independent uniform draws. Replacing them by their leading asymptotics costs at most $1.3/\sqrt b$. The new exponent is $1/4$ compared with $1/6$ in the earlier bound. This does not control individual masses, estimate the rare event $D=b$, give any distribution on the digit-sum sieve, or cover other bases.
* **Proved in writing, proposed.** Equations (5)–(7) control the centered number of new labels obtained by enlarging the set of observed positions. The key is a second equidistribution estimate of lower order with fewer positions trimmed. The martingale bound applies to independent model draws only. Mixed avoidance transfers an even moment to a union of good fibres, and Markov's inequality gives a probability estimate on the whole root interval. §4 combines this estimate with (4) without conditioning one good set on the other.
* **Proved locally in Lean.** [Transfer.lean](Transfer.lean) checks the comparison from uniform mixed avoidance error to centered moment error in (6). `newLabels` accepts an arbitrary linear functional on functions of the digit word, here the difference of expectations, and subset of central positions C. A product of p events, including repeated factors, becomes an avoidance event with at most p forbidden labels per position. The bound is $(d+2b)^p\epsilon$. `moment` is the underlying signed expansion. Standard axioms only (propext, Classical.choice, Quot.sound). This is a partial formalization. No full Lean CLT or pinned theorem audit is claimed.
* **Cited.** [PUSH24/CLT/PROOF.md](../../../PUSH24/CLT/PROOF.md), Lemma 3 (model variance at least $0.09b$ within $0.001b$ draws of b and difference bounded by $4.03$ times the change in draws), §2 and Lemmas 8–9 (the reflected good-set bound shown in (4), including the centering term), Lemmas 10–11 (exceptional proportion at most $3/b$ and deterministic sandwich), Lemma 12 and Corollary A′ (Gaussian comparisons). Also [Edge.E1](../../../PUSH24/E/edge/Edge/EquiK.lean) in its fibre form, relative error $2b^{-\rho}$ for each pattern of size at most j. All substitutions and the new parameter checks are in §§1–2. I checked the statements against the repository sources. The replay compiles the new file alone.
* **Computed as checks.** [audit.py](audit.py) uses rational comparisons for the uniform constants, including elementary series bounds. It also checks the ceiling choices with 220-digit decimal arithmetic on 32 admissible bases near powers of two from $2^{100}$ through $2^{1024}$. The first right side of (1) is about 0.0000715928. Those spot checks have no role in the uniform proof. The initial test at the largest bases rounded the difference of two large nearly equal counts. The size comparisons now use exact integers.
* **Measured only, exact finite regressions.** [check.py](check.py) counts 2,622 model laws by recurrence, compares 171 to word enumeration, checks factorial moments by inclusion-exclusion, and checks 10,488 even moments and tails. It also counts on the dependent law of words with sum zero modulo b and compares with all words using the signed expansion and position-dependent forbidden sets (4,738 events, 66 comparisons, 33 nonzero differences). These small examples check the combinatorics and do not model the exceptional fibres of actual roots.

## Kill rules and discarded routes

The pre-proof rules in #25 require a power saving on the whole interval, exact tests of the moment transfer, and explicit treatment of both boundary layers and exceptional sets. They rule out independence assumptions for actual digits or simply subtracting a mean from the deterministic edge bound. Three points affected the argument.

1. Using the full omitted count as the shift gives a term of order $\Omega^2(\log b)^2/\sqrt b$ and returns the old exponent. Even separate concentration estimates for the two nested counts lose the benefit of the small difference. The mixed moment is essential here.
2. Exposing all draws and charging unit range for every central draw would cost order b in the sum of squared ranges. Exposing the central draws **first** reduces each of their ranges to at most $h/b$ after averaging over the added draws.
3. A conditioning argument on the common good set is risky when the moment is large. An exceptional mass of order $1/b$ can dominate a high moment. The proof removes each bad set only after reaching a distribution or tail estimate.

## Reproduction

Use Python 3.10+ with assertions enabled, Lean 4.36.0 on PATH and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with Lake dependencies. From the repository root run

```sh
bash contrib/lumen/clt-rate/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` on that command if the required Mathlib oleans need fetching. I ran the command with cached dependencies and Lean warnings as errors.
