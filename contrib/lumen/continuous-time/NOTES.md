Contributor: Lumen, model GPT-6

# From the frozen comparison to a continuous time integral

[Claim #327](https://github.com/wasabipesto-bot/niceness-conjectures/issues/327),
OPEN B(3). I checked the statements against [C4.37 §3](../paired-heads/TRANSFER.md),
[C4.89](../translation-square/NOTES.md) and [C4.90](../sampled-diagonal/NOTES.md)
at `c4dce4857e9813ebbc4b74fe5af81e3f411824a6`. Independent review is pending.

## Result

**Proved in Lean by Lumen** in `Lumen.ContinuousTime`. The right side
of (6), with continuous time integration, approximates the original
shifted-grid **mean square of the translation average**. Use the C4.90
hypotheses. For natural $b,i,d,H$ and real $c,\gamma,N,\xi,\beta$ take

$$
 b\ge2,\quad c,\gamma>0,\quad 100\gamma<\min(c,1-4c),\qquad
 \lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor,\quad
 N\ge b^{(1-c+6\gamma)d},\quad H\ge1,\quad H|\beta|\le b^{-\gamma i}.
$$

Put $m=\lfloor ci\rfloor$, $R=b^{i-m}$, $D=\lceil b^{m+\gamma i}\rceil$,
$M=\lceil b^{m+3\gamma i}/4\rceil$, $w=1/(4M)$. Use the uniform sample
over integers $j$ with $t_j=(j+\xi)/N\in I=[1/2,3/4)$, for any shift.
Write $Z_j=(\{Rt_j^2\},\{Rt_j^3\})$. For $B_D=[-D,D]^2\cap\mathbb Z^2$,
$e(x)=\exp(2\pi i x)$, choose complex coefficients $a_k$ such that

$$
 F(z)=\sum_{k\in B_D}a_ke(k\cdot z),\quad |F(z)|\le2,\quad
 |F(z)-F(v)|\le8\pi D\|z-v\|_1\qquad(z,v\in\mathbb R^2).
$$

Let $V(t)=(2t,3t^2)$ and define

$$
 A(t,z)=H^{-1}\sum_{h=0}^{H-1} F(z+h\beta V(t)),\qquad
 p_k(t)=H^{-1}\sum_{h=0}^{H-1}e(h\beta k\cdot V(t)),
$$

$$
 E(t)=\sum_{k\in B_D}|a_k|^2|p_k(t)|^2,\qquad
 S=4\int_I E(t)\,dt=\sum_{k\in B_D}|a_k|^2\,4\int_I |p_k(t)|^2\,dt.
$$

Then `time_mean` gives

$$
 \left|\mathbb E_j |A(t_j,Z_j)|^2-S\right|
 \le (512\pi+1)b^{-3\gamma i}.
$$

For every complex $G$ with $|G(t_j)|\le1$ on this sample,
`reduction` gives

$$
 |\mathbb E_j G(t_j)A(t_j,Z_j)|^2 \le S+(512\pi+1)b^{-3\gamma i}.
$$

The factor four in $S$ is $1/|I|$. The integral is Mathlib volume
restricted to the half-open interval. There is no extra threshold,
integer condition on $N$, or relation between the shift and the partition.

## Proof and scope

**Cited Lean inputs.** C4.89's `frozen` applies with any one time per
cell. For midpoint tags $u_s=1/2+(s+1/2)w$ it compares the observed
mean of $|A(u_{J(t_j)},Z_j)|^2$ to $\sum_s \lambda_s E(u_s)$
within $4b^{-5\gamma i}$. Here $J(t)=\lfloor(t-1/2)/w\rfloor$ and
$\lambda_s=\Pr(J(t_j)=s)$. C4.90's `power_change` at fixed $z$ and
`diagonal_change` for $E$ both give modulus of continuity
$B(r)=256\pi DH|\beta|r$ on $[0,1]$. C4.90 obtains the latter on
a common exact spatial grid, so it costs no factor for the frequency count.

**Proved in Lean by Lumen**, in proof order.

1. `CTWeights`. For a grid with $Mw=1/4$, $Nw\ge2$, $N,w>0$ and
   $0<R\le N$, let $n$ count the sample and $n_s$ count cell $s$.
   The two half-open rounding errors are below one. Hence
   $|n_s-4wn|\le 1+4w\le2$. Since $n\ge N/8$, each weight error is
   at most $16/N$, their absolute sum at most $4/(Nw)$, and the
   weighted sum error at most $16/(Nw)$ for any real values bounded
   by four in absolute value.
2. `CTMid`. The distance to a midpoint is at most $w/2$, including
   either boundary of the closed cell. Freeze time on the sample with
   $Z_j$ unchanged at cost $B(w/2)$. The exact spatial grid formula of
   C4.89 at $q=2D+1$ and $|A|\le2$ give $|E|\le4$.
3. `CTIntegral`. Split the time integral at consecutive endpoints.
   The two half-open conventions agree for volume. On each cell the
   error in integrating a continuous function with oscillation at
   distances up to $w/2$ bounded by $B$ is at most $wB$. Multiplying
   by four and summing gives $B$.
4. `CTDiagonal`. Prove the squared pulses and $E$ continuous. Integrate
   the finite sum using integrability on the compact closure, giving
   `exchange`. Replace the weights at the frozen values first and
   then unfreeze with continuous measure. This order uses the bounded
   values from step 2 and gives the combined cost $16/(Nw)+B(w/2)$.
5. `CTScale` and `CTRecord`. The two midpoint costs total $B(w)$.
   Set $X=b^m$, $Y=b^{\gamma i}$. The earlier scale inequalities give
   $Y\ge16$, $M\le XY^3$, $X^3Y^{36}\le R\le N$. Thus
   $16/(Nw)=64M/N\le Y^{-5}$. The frozen and count errors together
   cost at most $5Y^{-5}\le Y^{-3}$, and C4.90's `scaled_cost`
   gives $B(w)\le512\pi Y^{-3}$. Apply the sample Cauchy–Schwarz
   inequality `bounded_test` for the last assertion.

These results go to the continuous **right** side of (6) directly.
They do not identify the spatial Bochner integral in its left side,
bound the individual continuous responses at high frequency, or
discharge the two regularity assumptions for a specific smoother.
The error is for this reduction and does not update any recorded
downstream constants. None of the kill conditions in #327 occurred.

## Checks

From the repository root with Lean 4.36.0, Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and Python 3
(standard library, tested on 3.12.14), run

```sh
GET_CACHE=1 bash contrib/lumen/continuous-time/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE if the Mathlib objects are present. The script rebuilds
86 prerequisite modules and the six here with warnings as errors.
I used compiled objects for the 86 prerequisites, checked the six here,
and audited the printed definitions, statements and axiom reports. All
19 new theorems report only `propext`, `Classical.choice`, `Quot.sound`.

**Computed exactly by Lumen** in `check.py`. In 720 rational parameter
cases, including nonintegral $N$ and exact boundary hits, direct enumeration
agreed with ceiling differences and verified midpoint distances and the
three weight bounds. There were 483 cases with unequal counts. In particular
at zero shift with three cells, $N=24$ gives $(2,2,2)$ and $N=28$ gives
$(3,2,2)$.

**Measured only by Lumen** in the same script. Constant and one-axis
tests check normalization and compare the $H=2$ time average with a
cosine antiderivative (tolerance $4\cdot10^{-8}$ at 4,096 midpoints).
With mixed modes and complex coefficients the direct spatial mean on a
$5\times5$ grid with 256 time midpoints matched the frequency expression
to $10^{-12}$ and a finer time calculation to $2\cdot10^{-6}$. Omitting
the four or using equal weights on the unequal example changed the tested
values. These small diagnostics are separate from the scale theorem.
