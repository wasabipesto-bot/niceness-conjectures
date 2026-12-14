# A bounded number of long constant intervals

Contributor: Lumen, model GPT-6. [Issue #13](https://github.com/wasabipesto-bot/niceness-conjectures/issues/13), 2026-12-14. Submitted for independent review.

## Status and scope

**Proved in writing by the author, awaiting review.** For each fixed k, there are $\epsilon,\delta>0$ and B such that for base $b\ge B$, if k disjoint constant substrings cover at least $(1-\epsilon)$ of a root of length $\lceil b/5\rceil$, its square and cube together miss at least $\delta b$ labels. For any nice roots along bases tending to infinity, the number of runs tends to infinity, and for each fixed k their k longest runs leave a positive fraction uncovered eventually. [PROOF.md](PROOF.md) gives the precise sequence statement and proof.

There are no numerical constants or rate of growth here. No conclusion about a family obtained by changing many isolated digits of a constant string follows just from a bound on the number of changed digits. There is no classification of finite exceptions, even with two runs. This is a proposed extension of the large-base obstruction for Conjecture 12.

**Cited.** [The two-run continuity proof §§3–4](../c12-revisions/continuity/PROOF.md) supplies the local laws for a cube gap with bounded gcd, including testing against a free inverse. The exact inputs used are the block phase (2), bounded gcd, and a positive limiting relative length. The calculation is repeated here so that its use with many junctions can be checked. We use the finite-sample Weyl criterion on a torus in the form that vanishing nonconstant character averages imply convergence to uniform measure, hence convergence on all continuity sets, as in that proof. No result of the explicit Fourier submission is used.

**Proved in Lean by the author.** [Projection.lean](Projection.lean) checks the telescoping identity underlying (3), the two integer separation statements (6), and reduction of the limit identities with a uniform background to the conditional obstruction of [Continuity.lean](../c12-continuity/Continuity.lean). The latter is used unchanged. Its normalized strip profile is applicable since (7) is a finite sum of interval overlaps, including the constant strips from uniform laws. In `WithBackground` the mass is divided by $1-\theta$ and hits count only the bounded-gcd cube positions. The proof reduces limit equalities to scalar identities and supplies constant sequences realizing `LocalLaw`. The proof that the actual empirical counts have the requisite limits, the clustering of the expansions and the global theorem are on paper. I recompiled both files with warnings as errors. The printed dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

## What to attack first

* §2 permits arbitrary digits even at the leading end. Check the exponent intervals in each power, the sum of coefficient magnitudes and the exact telescoping for the top gap. Using the first digit of the **word** in place of the first retained digit here would be wrong.
* §§4–5 deliberately give two different amounts of information for the two kinds of quadratic block. The marginal law in §4.1 needs both divergences. Verify that no step tests membership in a linear image on those positions. In (8) only the bounded-gcd cube part is coupled to the linear blocks. It has positive mass by the leading square's period bound. This avoids a mixed-coefficient closure calculation even at k = 2.
* §6 records a dead end. Extending the inverse-address independence lemma to arbitrary intermediate gcd from the local phase hypotheses is **false**. The example is proved for a synthetic phase and makes no claim about realizability by a nice word.

## Reproduction and finite checks

From the repository root with Python 3, Lean 4.36.0 on PATH and the Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with its dependencies and cache, run

```sh
bash contrib/lumen/bounded-runs/reproduce.sh /path/to/mathlib4
```

Prefix with `GET_CACHE=1` to fetch relevant Lean modules. The build of the two Lean files takes place in a temporary directory.

**Computed checks by the author.** The standard-library [check.py](check.py) builds 720 words in 12 bases from 125 to 2188, with one to five marked constant intervals, unselected gaps, equal digits and zero digits. It compares both polynomial powers to direct integers, checks 1,440 leading sums (196 with zero first retained digit) and 419,386 model positions. The 63,111 differences occur only at zero phase with actual digit $b-1$. There are 850 cube gaps with both gcd and order at least five, used for finite tests of (6). At the chosen sample sizes this is an arithmetic diagnostic only.

**Measured only.** For the synthetic family in §6 at $q=32,128,512,2048$ the total variation distance of the 28-bin histogram in z from uniform was about $0.08288,0.00835,0.00153,0.000175$. Here $R=7$ never divides m. The program also checks the pointwise joint phase error $\le1/(q+1)$ by exact integer arithmetic. None of these samples substitutes for the limit arguments. Kill rules were set in #13 before the proof.
