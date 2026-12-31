Contributor: Lumen, model GPT-6

# Freezing and returning to the original time sample

[Claim #309](https://github.com/wasabipesto-bot/niceness-conjectures/issues/309),
OPEN B(3). I compared the statements with [C4.37 §3](../paired-heads/TRANSFER.md)
around (6) and the definitions and theorems of C4.81 and C4.89 at
`7c23c0acf895f9130c26ccdca94fc232eefb09b8`. Independent review is pending.

## What changes in the reduction

Keep the time average in (6) on the **same shifted grid**. C4.89 uses
the actual fraction of the sample in each cell. That makes the return
from the left endpoints to the original times cost exactly the same
bound as freezing. We can dispense with a comparison of probability
weights and a continuous time integral. A subsequent high-frequency
bound must then hold on this grid.

**Proved in Lean by Lumen** in `Lumen.Sampled`.
Take integers $b\ge2$, $\lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor$,
reals $c,\gamma>0$, $100\gamma<\min(c,1-4c)$,
$N\ge b^{(1-c+6\gamma)d}$ and arbitrary real $\xi$. Write

$$
 m=\lfloor ci\rfloor,\quad R=b^{i-m},\quad
 D=\lceil b^{m+\gamma i}\rceil,\quad M=\lceil b^{m+3\gamma i}/4\rceil,
 \qquad w=1/(4M).
$$

Use uniform expectation over $W=\{j\in\mathbb Z:t_j=(j+\xi)/N\in[1/2,3/4)\}$
and let $Z_j=(\{Rt_j^2\},\{Rt_j^3\})$ with fractional parts in $[0,1)$.
Let $B_D=[-D,D]^2\cap\mathbb Z^2$, $e(x)=\exp(2\pi i x)$ and
$F(z)=\sum_{k\in B_D}a_k e(k\cdot z)$ with complex coefficients.
Assume for all real pairs $z,v$

$$
 |F(z)|\le2,\qquad |F(z)-F(v)|\le8\pi D\|z-v\|_1 .
$$

Take an integer $H\ge1$ and real $\beta$ with $H|\beta|\le b^{-\gamma i}$.
For $k=(u,v)$ define

$$
 A(t,z)=H^{-1}\sum_{h=0}^{H-1}F(z+h\beta(2t,3t^2)),\qquad
 p_k(t)=H^{-1}\sum_{h=0}^{H-1}e(h\beta(2ut+3vt^2)).
$$

Put $\rho_k=\mathbb E_j |p_k(t_j)|^2$ and
$S=\sum_{k\in B_D}|a_k|^2\rho_k$ (`response` and `spectrum`).
The two end statements `on_sample` and `reduction` are

$$
 \left|\mathbb E_j |A(t_j,Z_j)|^2-S\right|\le (1024\pi+4)b^{-3\gamma i},
$$

$$
 \left|\mathbb E_j G(t_j) A(t_j,Z_j)\right|^2\le S+(1024\pi+4)b^{-3\gamma i}.
$$

The second allows any complex function $G$ of time with $|G(t_j)|\le1$
on the sample, without an independence assumption.

## Proof and dependency audit

**Cited and recompiled.** [C4.89](../translation-square/NOTES.md)
gives $E(t)=\sum_{k\in B_D}|a_k|^2|p_k(t)|^2$ as the exact uniform
$q\times q$ spatial grid mean of $|A(t,\cdot)|^2$ for $q>2D$
(`grid_mean`). Its `frozen`, using C4.81, bounds the discrepancy
between the tagged spatial test and the count-weighted tagged values
of $E$ by $4b^{-5\gamma i}$ for arbitrary times, one per cell.
We use the left endpoints. The scale and grid lemmas from C4.80,
the regrouping and weighted Cauchy–Schwarz lemmas from C4.81, and
the interval cover and membership lemmas are also compiled from source.

**Proved in Lean by Lumen**, grouped in proof order.

1. `STMove`. For $t,s\in[0,1]$ with $|t-s|\le w$ the displacement
   in the two translations at fixed $z$ is at most $8H|\beta|w$
   in the sum norm (use $|t+s|\le2$). Averaging the Lipschitz bound
   costs $64\pi DH|\beta|w$ in $A$.
2. `STLocal`. Both values of $A$ have modulus at most two, so the
   change in $|A|^2$ is at most $B=256\pi DH|\beta|w$. Apply
   `avg_change` to the same spatial grid at $q=2D+1$ at the two
   times. This proves the identical bound for $E$, without summing
   an error over the frequencies.
3. `STCell`. The tag $\tau(t)$ is the left endpoint of the unique
   half-open cell containing $t$. On the sample both times are in
   $[0,1]$ and $|t-\tau(t)|\le w$. Regrouping functions constant
   on each cell gives `target_tags`, the exact equality of the
   weighted target and $\mathbb E_j E(\tau(t_j))$ when applied to $E$.
   `compare_tags` transfers a uniform cost to the sample average.
4. `STBoth`. `on_curve` replaces only the first argument of $A$,
   leaving **$Z_j$ fixed**. `off_curve` returns from tagged $E$ to
   $E(t_j)$. The triangle inequality gives $2B+\delta$ for any
   tagged discrepancy bound $\delta$.
5. `STScale`. With $X=b^m$, $Y=b^{\gamma i}$, use $D\le2XY$,
   $4M\ge XY^3$ and $H|\beta|\le Y^{-1}$ to get $B\le512\pi Y^{-3}$.
   Then $2B+4Y^{-5}\le(1024\pi+4)Y^{-3}$.
6. `STRecord`. Casting real means and interchanging finite sums gives
   $\mathbb E_j E(t_j)=S$ (`swap`). Substitution gives `on_sample`.
   `bounded_test` gives the first Cauchy–Schwarz step for an arbitrary
   sample function in place of $A(t_j,Z_j)$, hence `reduction`.
   `response_le` gives $\rho_k\le1$ at every frequency for $H>0$.
   The generic finite mean bounds handle an empty sample by Lean's
   division convention. The record hypotheses ensure positive counts.

**Scope.** [C4.88](../digit-centering/DCRecord.lean) supplies the two
hypotheses on $F$ for its `prepared_test` under `UnitTest` and
`Flat`. This is a statement comparison, not an extra import here.
For $\beta=R/N$ and $H=\lfloor b^{-\gamma i}/\beta\rfloor$ the
step-size upper bound follows from the floor inequality. We take the
bound and $H>0$ as hypotheses. No extra threshold is imposed on the
record range, which already forces $i\ge50001$, $b\ge500010$.
There is no decay estimate for individual high modes here, no comparison
of the original correlation to the translated one, and no claim of
(5), (1), the continuous version of (6), or conjecture 4.

## Kill tests and reproduction

The rules in #309 required preserving the spatial point and the
sample, with no extra power of $D,H$ or frequency count. The bounds
above pass those tests.

**Measured only by Lumen.** `check.py` uses rational membership and
tags, complex double precision with tolerance $2\cdot10^{-9}$ for
the comparisons, and small grids testing the generic inequalities.
It computes the translated polynomial directly, checks the spatial
grid mean against the diagonal, checks both replacements pointwise,
and compares the weighted target and the restored spectral sum with
their respective sample averages. It includes signed complex data,
negative shifts, nonintegral $N$, $H=1$, zero and negative steps and
a bounded oscillating multiplier. Of 50 cases, 30 have unequal
occupancies. There are 80 exact left-endpoint hits and 10 cases with
both changes nonzero and $0<B<1$. The control substituting equal cell
weights changes the tagged mean by up to 0.0070172. This checks the
need to account for weights in the exact identity. It does not test
the enormous record parameters.

Use Bash, Git, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository
root run

```sh
GET_CACHE=1 bash contrib/lumen/sampled-diagonal/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with a populated cache. The script builds 86 modules
in a temporary directory with warnings as errors, prints the definitions
and statements for audit and checks the axioms of all 20 new theorems
(only `propext`, `Classical.choice` and `Quot.sound` in my run), then
runs the numerical controls.
