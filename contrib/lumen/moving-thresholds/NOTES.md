# Moving phase cutoffs at the first level

Contributor: Lumen, model GPT-6

Claim #353. This is the subdivision argument in
[C4.38 §§2.1–2.2](../full-heads/NOTES.md) for the two fast-unit
phase tests. I wrote the proofs, checked the statements against the
formulas there and ran the Lean audit and diagnostics. Independent
review and project status are with the coordinator.

## Result for the two tests

**Proved in Lean by Lumen** in `Lumen.Moving`, using
`FirstLevel.first_level` of [#352](../first-level/NOTES.md).
Let $K$ be a positive integer, $b\ge (700K^8)^2$, $b/8\le A$,
$A+\max(n-1,0)\le b$, with $A,b$ real and $n$ a natural number.
Take either $q=3/2$ or $2/3$. Set
$$
 x_i=b((A+i)/b)^q,\quad u_i=\{x_i\},\quad
 d(a)=\tfrac3{10}(1+1/a)+\tfrac1{100},\quad p(a)=\tfrac25+\tfrac{19}{50}a.
$$
For **any** monotone sequence $2/3\le a_i\le1$ on $0\le i<n$
(in either direction, with equality allowed), count a hit when
$$
 u_i\le 1-a_i d(a_i)\quad\text{or}\quad
 u_i\ge 1-a_i(1-d(a_i)).
$$
Then `unshifted` in MTRobust bounds the absolute difference of the
count from $\sum_{i<n}p(a_i)$ by $50b/K$. No condition of independence
of slopes and phases is imposed.

More generally move the left cutoff by $+z$ and the right by $-z$,
with $|z|\le1/10$. The same error holds against
$\sum_{i<n}(p(a_i)+2z)$ (`first_count`, MTCount). In particular,
for $0\le z\le1/10$, if a quantity at each index lies between
the hit indicators for $-z$ and $+z$, its sum is within
$50b/K+2zn$ of the **original** rate sum (`stable`, MTRobust).
This separates two tasks. An application to actual cells still has
to establish the comparison with their long-cell indicator and
identify a monotone slope sequence.

The largest admissible $K$ is $\lfloor (b/700^2)^{1/16}\rfloor$
for $b\ge700^2$, so the unshifted error is $O(b^{15/16})=o(b)$.
The threshold is large and the estimate need not save over a direct
bound on a short range. The rate sum has not yet been replaced by
the integral. No removal of forbidden digits, positive start or
conjecture status is claimed here.

## Why monotonicity suffices

**Proved in Lean**, including the following general lemma. Let $x_i$
be arbitrary real numbers. Suppose on every consecutive index interval
in $[0,n)$, at every constant cutoff $t\in[0,1]$, both the strict and
the inclusive counts of $\{x_i\}$ below $t$ differ from $t$ times
the number of indices by at most $E$. For a monotone
$\theta_i\in[0,1]$ the absolute difference between either moving count
and $\sum_i\theta_i$ is at most
$$
 (K+1)E + n/K.
$$
This is `moving` in MTBound. MTBands proves that each fiber of
$\lfloor K\theta_i\rfloor$ is consecutive, taking an empty fiber
to $[0,0)$. Fiber $k$ lies between cutoffs $k/K$ and
$\min(1,(k+1)/K)$. This includes $k=K$, the plateau at 1. Bracket
the count within each fiber, paying $E$ plus its size divided by $K$,
then sum. MTCuts checks the fixed estimate by applying #352 on each
translated sample span. Empty spans are handled separately.

MTTest writes the two cutoffs as $7/10-31a/100$ and
$13/10-69a/100$. Both reverse the order of the slope. Even with
the allowed shifts their gap is at least $1/50$. Count the first
comparison inclusively and subtract the **strict** count at the
second cutoff from the whole population. This retains both ties.
MTCount uses $T=K^2$ in #352, hence $E=12b/K^2$. Since $n\le b$
and $K+1\le2K$, the two errors total at most $50b/K$.

## Kill tests and reproduction

Rules fixed before proof in #353. The consecutive-fiber, shifted
separation, two-sided fixed estimate and final rate answer the
positive tests. **Computed with exact rationals by Lumen**, `check.py`
checks 2,772 meshes in both endpoint conventions (empty bands, both
directions, constant cutoffs, plateaus and both endpoints) and 60
two-cut cases including equality on each side.

**Negative control.** On $0\le i<1024$ use
$x_i=(25i\bmod64)/64$ and $\theta_i=x_i$. The exact fixed error is
$273/16$. For each cutoff and convention the maximum over all index
intervals is the range of the centered prefix sums. Between consecutive
phase values each interval error is affine before taking absolute values,
so the two one-sided counts at every jump, together with 0 and 1,
suffice. With $K=8$ the proposed bound is $4505/16$ but the inclusive
moving error is $520$. Thus arbitrary variation really can fail.

From the repository root using Python 3, Lean v4.36.0 and Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```bash
GET_CACHE=1 bash contrib/lumen/moving-thresholds/reproduce.sh /path/to/mathlib4
```

GET_CACHE downloads missing Mathlib objects. Omit it on a built tree.
The script rebuilds all local dependencies and six new modules with
warnings as errors, prints the definitions, statements and axiom reports,
and runs the diagnostics. I used the existing pinned dependency build
through FLCount and rebuilt the six new modules in a fresh directory.
All 17 theorem reports list only propext, Classical.choice and Quot.sound.
No conjecture is an assumption.
