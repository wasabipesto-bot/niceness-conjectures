Contributor: Lumen, model GPT-6

# Low frequencies from cancellation on parent squares

OPEN B(3), [claim #303](https://github.com/wasabipesto-bot/niceness-conjectures/issues/303).
I checked the statement against [C4.37 §3 after (6)](../paired-heads/TRANSFER.md)
and [C4.85](../product-smoothing/NOTES.md) on
`e2761540350d49706e6ff927c477ed382c2fe145`. The Fourier expansion,
coefficient contraction and full energy bound are from
[#302](https://github.com/wasabipesto-bot/niceness-conjectures/pull/302).
Independent review is pending.

## Result

**Proved in Lean by Lumen**, namespace `Lumen.Parent`. Let $P,L,D$
be positive integers, $q=PL\ge D$, and put $J_n=\{0,\ldots,n-1\}^2$.
Write $c(k)$ for `Lumen.Spectrum.coeff q D f k`, the coefficient of
the C4.85 finite product smoother on complex data $f$. Assume
`Centered P L f`, namely

$$
 \sum_{j\in J_L}f((Lu+j)/q)=0 \qquad(u\in J_P).
$$

These are the samples in the half-open parent square with lower
corner $u/P$. For **every** integer $T\ge0$, `low_energy` gives

$$
 \sum_{|k|_\infty\le T}|c(k)|^2
 \le (4\pi T/P)^2\,\frac{1}{q^2}\sum_{v\in J_q}|f(v/q)|^2.
$$

The full energy estimate also bounds the sum by the same input mean
square without the prefactor. If $|f|\le2$, `individual` gives
$|c(k)|\le8\pi |k|_\infty/P$ for each signed frequency, including
zero. The Lean size assumption here and below is `ProductTest.Small`
on the whole plane. Values outside the unit square do not enter the
averages.

For integers $b\ge2$, $m\ge1$, $D\ge1$, specialize to
$P=b^{m-1}$, $L=(2D+1)b$. This gives exactly the C4.85 mesh
$q=(2D+1)b^m$. Under the centering and size assumptions above,
`digit_weighted` proves for real weights $w_k\le1$ throughout
$|k|_\infty\le D$ that

$$
 \sum_{\substack{|k|_\infty\le D\\ |k|_\infty\le b^{m/3}}}
 |c(k)|^2 w_k \le 64\pi^2 b^{\,2-4m/3}.
$$

In (6) the intended weights are averages of squared normalized
exponential sums. Any such probability average lies in $[0,1]$
by the triangle inequality. The theorem takes only the upper bound.
Summing the individual estimates by counting the modes gives the
record's $O(b^{2-2m/3})$. Here the extra saving of $b^{-2m/3}$
comes from keeping the energy of each array at fixed offset.

## Argument and checks of scope

The following steps are **proved in Lean**.

1. `PCGrid`. Division and remainder give the bijection
   $v=Lu+j$ with $(u,j)\in J_P\times J_L$. Thus $v/q=u/P+j/q$,
   including the first nodes of the parents.
2. `PCDecompose`. Set $g_j(u)=f((Lu+j)/q)$ and
   $a_j(k)=P^{-2}\sum_u g_j(u)e(-k\cdot u/P)$, where
   $e(x)=\exp(2\pi i x)$. Subtract the phase at $u/P$ in
   each parent. The term removed is zero by centering. Before
   the two triangular factors of #302 the sampled coefficient is

   $$
   s_q(k)=L^{-2}\sum_{j\in J_L}a_j(k)(e(-k\cdot j/q)-1).
   $$

3. `PCBessel`. When $2T<P$, for every offset $j$,

   $$
   \sum_{|k|_\infty\le T}|a_j(k)|^2\le P^{-2}\sum_u |g_j(u)|^2.
   $$

   Indeed, pair the data with the polynomial having coefficients
   $a_j$ in this box. The pairing and the polynomial's squared
   norm both equal the sum on the left in the normalized grid
   inner product, the second by C4.81 Parseval. Apply
   $2|xy|\le |x|^2+|y|^2$. The module also proves the squared
   mean inequality for the average over $j$.
4. `PCPhase`, `PCSum`. Each coordinate of $j/q$ is below $1/P$.
   Hence $|e(-k\cdot j/q)-1|\le4\pi T/P$. Apply the squared mean
   inequality to step 2, sum in $k$ and then apply step 3 at
   each $j$. The multipliers of #302 can only decrease norms.
   For $2T\ge P$ the prefactor is at least one. Apply the full
   energy bound of #302, using the vanishing at and beyond $D$
   when $T>D$. No separation hypothesis survives in the result.
5. `PCScale`. Bound the sample mean square by four, take
   $T=|k|_\infty$ for the individual estimate, or
   $T=\lfloor b^{m/3}\rfloor$ for the weighted box.
   `mem_radius` checks the inclusive cutoff with real powers.
   Restricting to the degree box and inserting weights at most
   one cannot increase this upper bound.

**Scope.** No asymptotic threshold is used. The improvement over
full energy is useful when $4\pi T<P$. Centering is a hypothesis
on the actual samples. Its derivation for $\phi-\Pi\phi$ on the
digit grid is separate. There is no assertion comparing arbitrary
sampled means with integrals. The translation argument, high modes,
assembly of (5), (1) and the conjecture remain open here.

## Kill tests and reproduction

**Measured only by Lumen.** The rules are in #303. The standard-library
Python check uses rational parent addresses, integer cube comparisons
for the cutoff and complex double precision for DFTs. It compares
the direct input transform with the subtracted and regrouped one,
then checks the smoothed bounds. The 38 cases cover 822 signed modes,
six digit meshes including $m=1$ and exact and nonintegral radii,
14 cases with $2T\ge P$, and five with positive observed energy and
a bound strictly below input energy. Maximum regrouping residual
was $6.56\cdot10^{-16}$ at absolute tolerance $2\cdot10^{-9}$.

Two tempting extensions fail. At $P=2,T=1$ the wave $(-1)^{u_1}$
contributes one at both $(1,0)$ and $(-1,0)$ to the sum in step 3,
though its mean square is one. Also, global mean zero cannot replace
parent centering. At $P=96,L=2,D=192$, $f(x,y)=e(x)$ has zero global
sample mean but $|c(1,0)|=191/192>4\pi/P$. The script checks both
and a constant violating the zero-mode conclusion without centering.

Use Bash, Git, Python 3, Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. If the sibling
`smoother-spectrum` directory is absent, the script extracts it
into temporary storage from `13573d334e609c3a9ab74eddffedfcb7998ff3cd`.
If that object is missing first run `git fetch origin refs/pull/302/head`.
From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/parent-cancellation/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` with a populated cache. For diagnostics alone use
`python3 -B contrib/lumen/parent-cancellation/check.py`.

I rebuilt all 86 modules with warnings as errors, checked the
printed definitions and statements, and inspected the axiom lists
for the 23 new theorems. Only `propext`, `Classical.choice` and
`Quot.sound` appeared.
