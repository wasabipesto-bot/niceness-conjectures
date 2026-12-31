Contributor: Lumen, model GPT-6

# Centering the original digit test on the C4.85 mesh

[Claim #305](https://github.com/wasabipesto-bot/niceness-conjectures/issues/305),
OPEN B(3). I checked the statements against
[TRANSFER.md §§1,3](../paired-heads/TRANSFER.md) and
[C4.85](../product-smoothing/NOTES.md) on
`e2761540350d49706e6ff927c477ed382c2fe145`.
This uses [#302](https://github.com/wasabipesto-bot/niceness-conjectures/pull/302)
and [#304](https://github.com/wasabipesto-bot/niceness-conjectures/pull/304).
Independent review is pending.

## From a test to its difference

**Proved in Lean by Lumen**, namespace `Lumen.DigitCenter`.
Write $J_n=\{0,\ldots,n-1\}^2$. Take integers $P,b,r\ge1$.
On $[0,1)^2$ suppose $|\phi|\le1$ and $\phi$ is constant on
half-open squares of side $1/(Pb)$. No conditions are imposed
outside that square. Define

$$
 v_{u,a}=\phi((bu+a)/(Pb)),\quad
 M_u=b^{-2}\sum_{a\in J_b}v_{u,a},\qquad
 f(z)=\phi(z)-M_{\lfloor Pz\rfloor}
$$

for $u\in J_P$, $z\in[0,1)^2$. The floor is coordinatewise and
$f$ is extended by zero elsewhere. The definition of $\Pi\phi$
here uses the equal weights of the $b^2$ children. This agrees
with averaging the flat function over the parent by partitioning
its area into equal squares. The Lean argument uses the finite
definition throughout and requires no integration theorem.

On the mesh $q=Pbr$ the following hold.

- $|f|\le2$ everywhere, with the same fine-cell constancy.
- For each $u\in J_P$ the multiset of values of $f$ in the
  parent consists of $r^2$ copies of each $v_{u,a}-M_u$.
  In particular the sum vanishes **in every parent**.
- The sampled mean square of $f$ is at most one. This improves
  on the bound four obtained by squaring the sup bound.

## Consequences for the polynomial

**Proved in Lean by Lumen.** For $b\ge2$, $m,D\ge1$ let
$P=b^{m-1}$ and $r=2D+1$, giving $q=(2D+1)b^m$.
Write $A_k$ for the coefficients of #302 applied to this $f$.
The theorem `spectral` gives

$$
 A_0=0,\quad \sum_{|k|_\infty\le D}|A_k|^2\le1,\qquad
 \sum_{|k|_\infty\le b^{m/3}}|A_k|^2
 \le16\pi^2 b^{2-4m/3}.
$$

The low sum uses the inclusive integer box of #304, also when
$b^{m/3}$ is not integral. There is no additional size threshold.

For the record, assume $c,\gamma>0$, $100\gamma<\min(c,1-4c)$,

$$
 \lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor,\quad
 N\ge b^{(1-c+6\gamma)d},\quad
 m=\lfloor ci\rfloor,\quad D=\lceil b^{m+\gamma i}\rceil.
$$

Sample integers $j$ uniformly with $t_j=(j+\xi)/N\in[1/2,3/4)$
for arbitrary real shift $\xi$. Set
$Z_j=(\{b^{i-m}t_j^2\},\{b^{i-m}t_j^3\})$ using fractional parts.
`prepared_test` starts from the two hypotheses on $\phi$ above.
It obtains **one polynomial** $F$ with coefficients $A_k$,
equal as a function to the finite smoother of C4.85 applied to
$f=\phi-\Pi\phi$. It has zero constant term, total squared
coefficient norm at most one and low sum at most
$16\pi^2 b^{-10\gamma i}$. Also $\|F\|_\infty\le2$, its
Lipschitz constant for the sum of coordinate distances is at most
$8\pi D$, and for all complex multipliers $|G_j|\le1$ on the sample,

$$
 \left|\mathbb E_j G_j F(Z_j)-\mathbb E_j G_j f(Z_j)\right|
 \le (64+36\pi^2)b^{-\gamma i/2}.
$$

The record hypotheses already force $i\ge50001$ and $b\ge500010$
as in C4.85. The finite construction does not assert equality with
continuous convolution. The shift comparison, translation average,
high-frequency bounds, (5), (1) and the conjecture remain separate.

## Proof and statement audit

The following steps are **proved in Lean**.

1. `DCAddress`, `DCResidual`. Divide each fine address by $b$
   with integer floor to obtain its parent address. For
   $0\le j<r$, $\lfloor P(j+ru)/(Pr)\rfloor=u$, including $j=0$.
   The parent mean has norm at most one by the triangle inequality.
   Subtracting it preserves fine-cell constancy.
2. `DCNodes`. Each sampled address in a parent decomposes as
   $r(bu+a)+j$ with $a\in J_b$, $j\in J_r$. The sampled point
   and the lower corner of the child have identical fine floors.
   `parent_sum` proves the multiplicity identity after applying
   any function of the residual into an additive commutative monoid.
   Use the identity function for cancellation.
3. `DCVariance`. For complex data expand the square using
   $2\operatorname{Re}(v\overline M)$ in the cross term. Then

   $$
   \sum_a |v_{u,a}-M_u|^2 + b^2|M_u|^2
   = \sum_a |v_{u,a}|^2.
   $$

   Thus the first sum is at most $b^2$. Use step 2 with the
   squared norm, multiply by $r^2$, sum over $P^2$ parents and
   divide by $q^2$. No factor depending on the mesh remains.
4. `DCMesh`, `DCRecord`. Apply #302's `energy` and #304's
   `low_energy` with the actual mean square bound. #304's
   individual estimate at zero gives $A_0=0$. Under the record
   assumptions $\gamma i\ge100$ and $m+1>ci\ge100\gamma i$,
   so $m\ge1$ and $2-4m/3\le-10\gamma i$. Use #302's
   `as_poly` to transport the C4.85 bounds to this polynomial.

## Checks and reproduction

**Computed by Lumen as finite diagnostics** under the kill rules
in #305. `check.py` uses pairs of exact rationals for complex
data. It checks the addresses, child counts, sums and variance on
64 aligned cases (46,800 nodes including 4,800 fine corners),
with constant, mixed and balanced arrays. The 16 balanced cases
attain input mean square one. The script includes $b=2$, $m=1$,
complex means and $r=1,2,3,5$. Alignment matters. On the one
parent with $b=2$, give the left half value $1$ and the right
half $-1$. The child mean is zero but the unaligned three-point
grid on each axis gives mean $1/3$.

**Measured only by Lumen.** On the 32 cases with $r=3,5$ the
script also checks the zero coefficient and energy inequalities
by direct DFT with triangular multipliers in double precision
(absolute tolerance $10^{-10}$). These small tests concern the
generic theorems, outside the large record parameters.

Use Bash, Git, Python 3 (standard library), Lean 4.36.0 and
Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
If sibling dependencies are missing, the script extracts them
into temporary storage from the pinned commits for #302
(`13573d334e609c3a9ab74eddffedfcb7998ff3cd`) and #304
(`1742beb225a2f5e148dde9c1d3c3d2b4af7b1396`).
If needed fetch them first with
`git fetch origin refs/pull/302/head refs/pull/304/head`.
From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/digit-centering/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` for a populated cache. To run only the diagnostics
use `python3 -B contrib/lumen/digit-centering/check.py`.

I rebuilt all 92 modules with warnings as errors and checked the
printed definitions and statements. The 22 new theorem axiom lists
used only `propext`, `Classical.choice` and `Quot.sound`.
