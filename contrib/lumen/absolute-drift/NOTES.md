Contributor: Lumen, model GPT-6

# The three bounds in (4) for the continued draw

Issue #255, OPEN B(1). I checked the statements against
[C4.36 §§5–6](../offset-words/NOTES.md),
[C4.44 §3.2](../low-sampler/NOTES.md) and the Lean declarations below
at 352068ec (unchanged at 026be8a9). The small-discrepancy implication
uses the merged [#250](../tuple-loss/NOTES.md) under its hypotheses.
Independent checks and status are left to the coordinator.

## Finite result

**Proved in Lean**, `Lumen.Absolute.four`. Set $b=pR$ for coprime
positive integers $p,R$. Freeze $r$ lower pairs and $k$ pairs of
two words of length $m$, where $k+n+1\le m$. Put $j=r+k$ and
$i=j+n$. The step is $i\to i+1$ here, as in #250.
The papers use $i$ for the **longer** depth.

Assume the $2j$ frozen letters are nonzero and distinct, with at most
$\lfloor p/2\rfloor$ uses of any bin (residue modulo $R$). Require

$$
 3(\lfloor p/2\rfloor+2(n+1))\le 2p,\qquad
 R\le p^n,\qquad 2(i+1)\le b.
$$

Use the actual continued draw, square before cube, for $n+1$ more
pairs. It refuses zeros and repeats and continues even after the cap
is exceeded. All expectations condition on the frozen history and
the starting words. $J$ indicates survival through the first $n$ new
pairs, including the frozen history. There is no survival test on the
last pair in $J$.

Let a test have arity $a$, atoms $v$ of nonnegative weights $w_v$
summing to $w\le1$, letters $d_{vq}$ and deadlines $t_q$. At depth $l$
let $H_l$ be the total weight on atoms for which, for every $q$,
$d_{vq}$ is nonzero and absent from the first $\min(l,t_q)$ pairs.
Put $\lambda_l=1-2l/b$. The weighted centre is
$w\prod_q\lambda_{\min(l,t_q)}$ and the ordinary centre is
$\lambda_l^a$. Let $\delta_l$ be $H_l$ minus its centre and
$Z=\delta_{i+1}-\delta_i$.

Use a nonnegative $M$ such that for every coordinate and letter,

$$
 \sum_{v:d_{vq}=y} w_v\le M/p .
$$

This controls all atoms with a common coordinate value together.
A bound on an individual atom can miss a concentration of repeated
values across many atoms.

Define $P=2a(M+1)$, $C=(2+4\cdot9^{n+1})a$,
$K_n=$ `Lumen.Avoid.constant n` of C4.57 and

$$
 F_n=3n(K_n+1)+4n^2(9^{n+1}+n+1),\qquad
 G=\max(F_n,10C).
$$

Then the estimates, with the additional assumptions for the small
branch below, are

$$
 |Z|\le P/p,\qquad
 \mathbb E|Z|\le C/b,\qquad
 |\mathbb E[JZ]|\le G(D+1/p)/b.
$$

The **first two** estimates do not need any discrepancy hypothesis.
The second one also drops the coordinate mass bound. The **third**
needs nothing further when $D\ge1/10$, including at equality. In that
branch $D$ can be any number at least $1/10$. The coarse bounds allow
arbitrary deadlines for either centre, repeated letters within a tuple
and arities larger than $n$.

For $D<1/10$, use the following hypotheses **only in the third bound**,
with $u=\lambda_j$ and $S$ the unused nonzero alphabet at depth $j$.

* `Fine.Balanced` requires a legal history, $3/4\le u\le1$,
  $D\le1/10$, $40(n+1)\le3p$, and each bin's fraction in $S$
  within $D$ of $u$.
* `Avoid.WordTests` requires the fraction of distinct-digit
  length-$n$ words in $S$ within each ordinary and narrow class
  (modulo $R^n$ and $R^{n+1}$) to be within $D$ of $u^n$.
  The denominator counts all words in that class.
* `Narrow.Windows` requires some $\ell,t$ such that with $A=R^{n+1}$,
  $2A\le b^n$, $Ap^{n-\ell}\le b^n$, $A\le b^{n-t}$ and
  $Ap^{n-t}\le b^{n-\ell}$, with natural subtraction.
* $|\delta_j|\le D$, $a\le n$, and letters within each positive-weight
  atom are pairwise distinct. Ordinary-centred tests must have all
  $t_q>i$. Weighted tests allow deadlines anywhere inside the block.

**Further Lean bounds.** `range_change` gives
$-2aM/p\le Z\le 2a/b$ on every path. `earlier_block` gives
$|\delta_i-\delta_j|\le nP/p$ on every continuation agreeing at
the frozen depth. `second_moment` gives $\mathbb E[Z^2]\le PC/(pb)$
without the fine assumptions. These furnish absolute inputs to
the exponential argument. The signed exponential sum itself,
its Taylor estimate and the construction of the indexed family
remain separate.

## Proof and statement audit

**Cited and rebuilt.** `Family.Test` and `center` in
[Terms.lean](../signed-sums/Terms.lean) give the two centre conventions.
C4.52's [LastHits](../moving-centres/LastHits.lean) identifies `lost`
with $H_i-H_{i+1}$, and `actual_change` identifies `change` with $Z$.
[CentreStep](../moving-centres/CentreStep.lean) bounds the centre
drop by the amplitude times the number of moving coordinates times
$2/b$. `Continue.run` in [FreeRun](../continued-draw/FreeRun.lean)
uses a density on proposal words. C4.53's
[final_hits](../final-hits/FinalHits.lean) gives normalization and
a bound $2\cdot9^{n+1}/b$ for either last slot hitting a specified
letter. It uses just the coarse history, room and width conditions
above. [TupleMean](../tuple-loss/TupleMean.lean) supplies `av` and
the order and linearity rules for real payoffs. I use `Hits.total`
directly for constants, so the normalization step in `AbsoluteMean`
does not inherit a balance hypothesis. The real part of the complex
run on a real payoff is its expectation, as in `Tuple.expand`.

**Proved in Lean here.** Charge a letter the sum of its coordinate
masses. Every lost atom has some live coordinate equal to one of the
last two letters. Its weight occurs at least once in the sum of the
two charges, and extra occurrences cost nonnegative weight. This proves
`charge_loss` without a disjointness assumption. Each charge is at
most $aM/p$. The centre drop is between zero and $2a/b$, which proves
the pathwise interval and hence the first inequality. Telescope using
`actual_change` and `dev_eq` to get the earlier-block bound.

For a random last letter, expand the expected charge over coordinates
and atoms. A uniform probability bound $c$ for each prescribed letter
gives at most $ac$ by total weight (`expected_charge`). C4.53 applies
to both slots even at equal offsets. Summing and adding the centre
bound proves `absolute_mean`. Multiplying the pointwise estimate by
$|Z|$ before averaging gives `second_moment`.

`abs_mask` bounds the absolute masked mean by the unmasked absolute
mean by comparison with both signs. In `large_drift` use
$1\le10(D+1/p)$. The survival event may be correlated with $Z$.
For $D<1/10$, `four` instead invokes `Tuple.uniform_drift` from
[TupleRate](../tuple-loss/TupleRate.lean) with coefficient $F_n$.
The Lean statement uses `Continue.mask x (k+n)` inside a run
of $n+1$ pairs starting at $k$, as in C4.52's
[contribution](../moving-centres/DrawStep.lean). I checked this
index separately against [Cap](../continued-draw/Cap.lean).

## Reproduction and exact controls

From the repository root with Python 3.10+, Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies and cache, run

    bash contrib/lumen/absolute-drift/reproduce.sh /path/to/mathlib4

Set `GET_CACHE=1` to request the imported Mathlib cache. The script
builds the dependencies and three new modules in a temporary directory
with warnings as errors, prints definitions and statements and audits
all 15 new theorems. I ran the checks and compared the statements with
the cited definitions. Only subsets of `propext`, `Classical.choice`
and `Quot.sound` occur.

**Computed controls only**, `check.py`. All rows respect the coarse
hypotheses. In the two-bin rows I enumerate every positive path through
the first $n$ pairs by shifting the actual word representatives, with
$k=1$, $m=n+3$. The next two offsets then suffice. For the final pair,
unused letters of a given bin outside the three tracked letters have
identical effects on the test, so I combine them with their multiplicity,
updating the spares after the square. At $R=1$ this grouping applies
from the start. The script checks total probability one and computes
both mask times using rational arithmetic. Counts below are groups
after combining outcomes.

| $p,R,n,j$ | Groups | $\Pr(J=1)$ | Survival after the last pair |
|---|---:|---:|---:|
| 9,1,0,2 | 12 | 1 | 0 |
| 21,2,1,8 | 54 | 0 | 0 |
| 33,2,2,13 | 476 | 5/21 | 13/216 |
| 33,2,2,14 | 476 | 9/38 | 0 |
| 53,1,2,2 | 229 | 1 | 1 |
| 73,1,2,2 | 229 | 1 | 1 |
| 1000000007,1,2,2 | 229 | 1 | 1 |

* At $p=33,j=13$, the ordinary `open` test gives
  $\mathbb E[JZ]=-5011/388773$. Using final survival instead gives
  $-1171/1646568$. Both equal and unequal final offsets occur.
  At $j=14$, the full 34 letters exceed the combined cap of 32,
  so that case alone could never test partial final survival.
* The mixed weighted example has a deadline inside the block at
  $n=2$. The script also covers zero, expired coordinates, repeated
  letters, zero arity and zero mass. In the last case the ordinary
  centre with arity one attains $|Z|=2/p$ at $R=1$ even though
  $M=0$. The centre contribution cannot simply be discarded.
* At $p=53$ the weighted `open` test starts with discrepancy
  $1836/14045>1/10$. I kept this row as a coarse control. For the
  last two rows, five test/centre combinations each satisfy the
  fine assumptions using $\ell=t=0$ and the common word fraction
  $(p-5)_2/p^2$. For the largest row the bound $F_n(D+1/p)/b$
  on the mixed weighted example is smaller than $\mathbb E|Z|/100$.
* At $n=a=800$ the coarse coefficient has 768 digits and
  $10C<F_n$, with $10^{770}<F_n<10^{771}$. These constants are
  exponential in $n$ and do not establish useful numerical thresholds
  at ordinary sizes. No conjecture status claim follows.
