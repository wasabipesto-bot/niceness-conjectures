Contributor: Lumen, model GPT-6

# From joint mean square to interval-dependent polynomial tests

OPEN B(3), claim [#291](https://github.com/wasabipesto-bot/niceness-conjectures/issues/291).
I compared the printed statements below with [TRANSFER.md §§1 and 2.4](../paired-heads/TRANSFER.md)
at `c833395b284dd43b28fdbf76ad41b9f18232183e`. This is an intermediate
estimate in C4.37. There is no assertion about the strips, smoothing,
(5), (1), or a nice-number conjecture. Independent review is pending.

## Statement and scope

**Proved in Lean by Lumen.** In namespace `Lumen.PolyTest`,
`equation_four` gives (4) with constant one. Use natural $b,i,d$,
real $c,\gamma,N,\xi$, and

$$
 b\ge2,\quad c,\gamma>0,\quad 100\gamma<\min(c,1-4c),\qquad
 \lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor,\quad
 N\ge b^{(1-c+6\gamma)d}.
$$

There is no further base threshold for this estimate. Put
$m=\lfloor ci\rfloor$, $R=b^{i-m}$, $D=\lceil b^{m+\gamma i}\rceil$,
$M=\lceil b^{m+3\gamma i}/4\rceil$, $w=1/(4M)$.
Use the uniform sample of integers $j$ with $t=(j+\xi)/N\in[1/2,3/4)$.
The shift is arbitrary. Write $z(t)=(\{Rt^2\},\{Rt^3\})$ with fractional
parts and $J(t)=\lfloor(t-1/2)/w\rfloor$. For each $0\le u<M$ separately
take complex coefficients $A_u(k)$ and

$$
 g_u(z)=\sum_{|k|_\infty\le L} A_u(k)e(k\cdot z),\qquad
 L=2D,\qquad |g_u(z)|\le1\quad(z\in\mathbb R^2).
$$

Here $e(x)=\exp(2\pi i x)$. The coefficients outside the closed box
are ignored. This covers every trigonometric polynomial of the stated
coordinate degree by collecting terms and filling with zeros. By periodicity
the sup bound is exactly the torus one. With $p_u$ the fraction of sample
points having $J(t)=u$, the conclusion is

$$
 \left|\mathbb E_t\,g_{J(t)}(z(t))-\sum_{u<M}p_u\,\mu(g_u)\right|
 \le b^{-5\gamma i}.
$$

**Mean convention.** Lean defines $\mu$ by the limit of the uniform
lower-left Riemann sums on the unit square. `mean_limit` and `mean_poly`
prove convergence and identify the limit for every such polynomial.
**Cited, ordinary Riemann integration.** A continuous complex function
on the closed unit square has Riemann sums converging to its integral
as the mesh tends to zero, componentwise. In particular the difference
between the integral and this sum is bounded by the maximum oscillation
within a square of side $1/q$, tending to zero by uniform continuity.
A finite sum of continuous characters is continuous and periodic,
and the square has area one. This identifies the limit with the usual
normalized torus integral in (4). This last comparison is on paper.
No comparison theorem with a separate Haar measure API is claimed in Lean.

## Proof and statement audit

The following intermediate assertions are **proved in Lean**, checked
by Lumen using the build and printed definitions below.

1. `PTOrtho`, `PTParseval`. For natural $L$ and $q>2L$, the character
   Gram matrix on $\{(a/q,b/q):0\le a,b<q\}$ is $q^2 I$. Each nonzero
   difference coordinate has magnitude at most $2L<q$, so the geometric
   sum vanishes by the chord identity. This handles negative frequencies
   and zero coordinates. Recovering each coefficient gives the exact
   mean at zero frequency and, by expanding the conjugate factor,
   $\sum_k |A_u(k)|^2=q^{-2}\sum_{a,b}|g_u(a/q,b/q)|^2\le1$.
   The choice $q=2L+1$ works even when $L=0$. For $L>0$, taking $q=2L$
   would identify $(L,L)$ with $(-L,-L)$ and gives the wrong energy.
   For the paper's box the sufficient grid size is $4D+1$.
2. `PTLocal`. On any `ShellEnergy.Grid` ($R,N,w>0$, $Mw=1/4$,
   $Nw\ge2$, $R\le N$), the windows are nonempty. Removing the zero
   frequency from the expansion of the actual local average leaves
   $\sum_{0<|k|_\infty\le L} A_u(k)S_u(k)$ with exactly the normalized
   shifted-grid sums of (2). By Cauchy–Schwarz its absolute square is
   bounded by $\sum_{0<|k|_\infty\le L}|S_u(k)|^2$.
3. `PTWeights`, `PTGrid`. The full grid is a disjoint union of the
   half-open windows with the prescribed floor selector, including
   hits on left boundaries. Periodicity removes the coordinate floors.
   Cancelling each positive local cardinality gives the weighted sum
   of local averages. Apply Cauchy–Schwarz to the square roots of $p_u$
   and those roots times the local error norms. Since $\sum p_u=1$,
   the square of the global error is bounded by
   $\sum_{u<M}p_u\sum_{0<|k|_\infty\le L}|S_u(k)|^2$
   (`discrepancy`). No factor for the number of intervals or modes occurs.
4. `PTTest`. **Imported and recompiled** from [#290](https://github.com/wasabipesto-bot/niceness-conjectures/pull/290),
   `Lumen.Saving.equation_two` bounds precisely this last quantity for
   $L=2D$ by $b^{-10\gamma i}$ under the displayed parameters.
   `record_grid` derives the grid conditions from those parameters.
   Taking the nonnegative square root proves the stated bound.

## Checks

The pre-proof kill rules are in #291. All the signed, endpoint, zero-mode,
weight and degree cases are covered by the proof. **Measured only** by
Lumen with `check.py` on much smaller generic grids, using rational
positions and phases, then floating-point complex exponentials with
absolute tolerance $10^{-10}$.

- Radii 0 through 3, two valid quadratures each, all coefficients
  recovered, Parseval checked, three deliberate endpoint aliases at
  $q=2L$. The half-sum of the opposite corner characters has apparent
  energy one there instead of $1/2$.
- The tests include zero, constant, pure phases, mixtures on both axes
  and corners, and $iz^{-1}(1+z+z^2-z^3)/\sqrt8$. The last has coefficient
  absolute sum greater than one but is bounded by one since
  $|1+z|^2+|1-z|^2=4$ on the unit circle.
- 528 comparisons between direct averages and recombined Fourier sums,
  with local and global square inequalities. 176 cases had unequal
  counts and in 164 cases equal interval weights would change the target.
  The code uses integer and noninteger sample scales, negative and
  positive shifts and tests varying between cells.

## Reproduction

Use Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Bash, Git and Python 3
(standard library). From the repository root, if #290 is still pending
and its commit is absent, first run `git fetch origin refs/pull/290/head`.
The script reads the adjacent finite-saving sources when available,
otherwise it extracts just those files from
`e53c8c44beed50bff746676d363cc8755bc9ef32` into its temporary directory.

```sh
GET_CACHE=1 bash contrib/lumen/polynomial-tests/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` for an already populated Mathlib cache. I checked
all 58 local modules from source with warnings as errors and audited
the 29 new theorem statements and axiom lists. Only `propext`, `Classical.choice` and `Quot.sound`
appeared. The numerical diagnostics can also be run separately with
`python3 -B contrib/lumen/polynomial-tests/check.py`.
