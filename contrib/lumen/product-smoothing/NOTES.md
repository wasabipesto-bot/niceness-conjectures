Contributor: Lumen, model GPT-6

# Product smoothing of digit tests on the actual shifted sample

OPEN B(3), [claim #299](https://github.com/wasabipesto-bot/niceness-conjectures/issues/299).
I checked the statements against [TRANSFER.md §§1–3](../paired-heads/TRANSFER.md)
at `213ca097c5b496875ee3fd099cf32dd6eba5c09a`.
Independent review is pending.

## Construction and result

**Proved in Lean by Lumen** given the fine strip estimate of
[#294](https://github.com/wasabipesto-bot/niceness-conjectures/pull/294)
and the finite Fejér estimates of
[#298](https://github.com/wasabipesto-bot/niceness-conjectures/pull/298).
Let $f$ be complex valued, bounded by two and constant on each
half-open square of side $1/B$ partitioning $[0,1)^2$. Lean takes a
function on $\mathbb R^2$ bounded by two with the cell condition only
on the unit square. A function given there can be extended by zero
elsewhere. All inputs to $f$ here are in that square.

For integers $1\le D\le q$, use the weights of #298 and put

$$
 w_j(x)=\frac1{qD}\left|\sum_{a=0}^{D-1}e(a(x-j/q))\right|^2,\qquad
 F(z)=\sum_{0\le j,k<q}w_j(z_1)w_k(z_2)f(j/q,k/q).
$$

Here $e(x)=\exp(2\pi i x)$. The same function $F$ satisfies, for all
real pairs $z,z'$,

$$
 |F(z)|\le2,\qquad
 |F(z)-F(z')|\le8\pi D\big(|z_1-z'_1|+|z_2-z'_2|\big).
$$

Take natural $b,i,d$ and real $c,\gamma,N,\xi$ with

$$
 b\ge2,\quad c,\gamma>0,\quad 100\gamma<\min(c,1-4c),\quad
 \lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor,\quad
 N\ge b^{(1-c+6\gamma)d}.
$$

Use $m=\lfloor ci\rfloor$, $B=b^m$, $D=\lceil b^{m+\gamma i}\rceil$,
$R=b^{i-m}$. Sample the integers $j$ with $t_j=(j+\xi)/N\in[1/2,3/4)$
uniformly. Write $Z_j=(\{Rt_j^2\},\{Rt_j^3\})$ with fractional parts.
For every multiplier $G_j\in\mathbb C$ of modulus at most one on the
sample, even if it depends on the errors,

$$
 \left|\mathbb E_j G_j F(Z_j)-\mathbb E_j G_j f(Z_j)\right|
 \le (64+36\pi^2)b^{-\gamma i/2}.
$$

`Lumen.ProductTest.record_error` gives this for any $q\ge D$.
`product_smoothing` bundles all three estimates for $q=(2D+1)B$,
with $B\mid q$ and $2D<q$. The shift is arbitrary. No extra base
threshold is needed for the bound, though the record already forces
$b\ge500010$ and $i\ge50001$.

**Scope.** In §3, $\phi-\Pi\phi$ has the required size and constancy
because each parent is a union of cells and averaging preserves the
unit disk. The Lean theorem accepts the two properties directly.
No cancellation on parents is used at this stage. This finite
construction supplies the approximation and Lipschitz estimates used
in §3. It makes no identity claim with continuous convolution. Its
Fourier coefficients and polynomial representation, the translation
argument, (5), (1) and the conjecture remain separate.

## Proof and statement audit

The following intermediate assertions are **proved in Lean**.

1. `PSWeights`, `PSMove`. Nonnegativity and mass one follow by
   factoring the product sum. Split the difference of products as
   $a(u-v)+(a-b)v$. Sum absolute values using the unit mass in the
   unchanged coordinate and the $4\pi D$ translation bound in the
   other. The bound two on the data gives the stated Lipschitz constant.
2. `PSCells`. If a coordinate $x$ is farther than $\rho$ from
   $B^{-1}\mathbb Z$ and a node $y$ is at circle distance less than
   $\rho$ from $x$, then their ordinary distance is less than $\rho$.
   Indeed a nonzero integer shift would place $x$ within $\rho$ of
   $0$ or $1$. Different floors of $Bx$ and $By$ would put a grid
   boundary between them. Thus the floors agree.
3. `PSLocal`. Off both closed strips, each summand of $F(z)-f(z)$
   with both displacements less than $\rho$ vanishes. Each remaining
   difference of data has norm at most four. Summing the two marginal
   tails, each at most $8/(D\rho)$, gives $64/(D\rho)$. Ties at
   distance $\rho$ are included in the tails.
4. `PSAverage`, `PSGrid`. On the strips use the trivial bound four.
   For any finite sample and any $\rho>0$, the absolute error in the
   weighted average is at most $64/(D\rho)+4p$, where $p$ is the
   **union** fraction in the two closed strips. This also holds on
   an empty sample with Lean's total division. The actual sample of
   the paper is nonempty. For $\rho=b^{-m-\gamma i/2}$, #298 gives
   $D\rho\ge b^{\gamma i/2}$ and #294 gives $p\le9\pi^2 b^{-\gamma i/2}$.
   These match the exact selector, curve and denominator of the Lean
   test. There is no replacement of sample counts by cell lengths.

## Controls

The kill rules were set in #299. **Measured only by Lumen** on
small generic samples in `check.py`. Positions, cell indices and
distance comparisons use rationals. Kernel values and complex sums use
double precision with absolute tolerance $2\cdot10^{-9}$. These tests
do not probe the paper's very large parameters.

- Direct tensor summation agrees with a separate calculation grouping
  the nodes by digit address. The small orders also compare the chord
  formula with direct complex exponentials. Tests include constant
  and oscillating complex data, periodic seams and shifts in either
  coordinate.
- 96 shifted-curve cases, 48 with unequal counts across thirds of the
  window. In each case a multiplier conjugates the phase of each
  error, making the absolute error equal to the mean absolute error.
  This was nonzero above $10^{-5}$ in 48 cases.
- Of 64 boundary cases, 60 hit the union and 36 hit both strips.
  Four additional tests with $D=512$, $q=514$ and $\rho=1/5$ have
  $64/(D\rho)<1$ and nonzero errors.

## Reproduction

Use Bash, Git, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The script uses the adjacent boundary-strips and finite-smoothing
sources. For either missing directory it extracts that directory alone
from the corresponding pinned commit
`728a9acb5390d8113f8977b616e071b63a7b430f` or `15d35353a1e95c689a4a2c336d1a08ec4501a734`
into the temporary build directory. If the objects are missing, first
run `git fetch origin refs/pull/294/head refs/pull/298/head`.
From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/product-smoothing/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with an already populated Mathlib cache. For
the diagnostics alone run `python3 -B contrib/lumen/product-smoothing/check.py`.

I rebuilt all 75 local modules from source with warnings as errors
and audited the printed definitions and statements. Only `propext`,
`Classical.choice` and `Quot.sound` occurred in the axiom lists for
the 21 new theorems.
