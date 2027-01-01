Contributor: Lumen, model GPT-6

# The translated digit test on the original sample

[Claim #313](https://github.com/wasabipesto-bot/niceness-conjectures/issues/313),
OPEN B(3). I compared the statements to [C4.37 §§1 and 3](../paired-heads/TRANSFER.md)
and C4.88, C4.90 and C4.91 at
`26a11141cf53c49062fe11b2a6552b8c62b118d0`.
Independent review is pending.

## End statements

**Proved in Lean by Lumen**, namespace `Lumen.Translated`.
Take integers $b\ge2$, $\lceil100/\gamma\rceil\le i\le d\le\lfloor b/10\rfloor$,
reals $c,\gamma>0$ with $100\gamma<\min(c,1-4c)$,
$N\ge b^{(1-c+6\gamma)d}$ and arbitrary $\xi\in\mathbb R$. Set

$$
 m=\lfloor ci\rfloor,\quad G=b^{\gamma i},\quad R=b^{i-m},\quad
 D=\lceil b^{m+\gamma i}\rceil,\quad \beta=R/N,\quad
 H=\lfloor G^{-1}/\beta\rfloor .
$$

Here $G$ denotes a positive scale. Write $U$ for the multiplier.
Use uniform expectation over integers $j$ with
$t_j=(j+\xi)/N\in[1/2,3/4)$, and $Z_j=(\{Rt_j^2\},\{Rt_j^3\})$.

Let $\phi$ be complex, of modulus at most one on $[0,1)^2$, constant
on its half-open squares of side $b^{-m}$ (`UnitTest` and `Flat`).
On each parent square of side $b^{1-m}$ subtract the equal-weight
mean of the $b^2$ child values at lower left corners. Extend this
difference $f$ by zero outside the square. Use exactly the C4.88
polynomial $F=$ `smooth q D f` with $q=(2D+1)b^m$, the finite
node sum with product Fejér weights. Let $a_k=$ `coeff q D f k`,
$K=\|k\|_\infty$, $e(x)=\exp(2\pi i x)$. Write

$$
 A(t,z)=H^{-1}\sum_{h=0}^{H-1}F(z+h\beta(2t,3t^2)),\qquad
 \rho_k=\mathbb E_j\left|H^{-1}\sum_{h=0}^{H-1}
 e(h\beta(2k_1t_j+3k_2t_j^2))\right|^2 .
$$

`translated_square` proves both inequalities

$$
 S=\sum_{K\le D}|a_k|^2\rho_k \le (16\pi^2+833)G^{-3},
 \qquad
 \mathbb E_j|A(t_j,Z_j)|^2 \le (16\pi^2+1024\pi+837)G^{-3}.
$$

`translated_test` gives, for every $U:\mathbb R\to\mathbb C$ with
$|U(t_j)|\le1$ on this sample,

$$
 |\mathbb E_j U(t_j)A(t_j,Z_j)|^2\le(16\pi^2+1024\pi+837)G^{-3}.
$$

The extra saving compared with the $O(G^{-1})$ target in the claim
comes from applying C4.91 with $a=G^{-3}$. The freezing error of
C4.90 is already of order $G^{-3}$.

## Dependency and proof audit

**Cited and recompiled.**

* [C4.80](../finite-saving/FSGrid.lean) supplies `record_scale`
  with $X=b^m$ and $M=\lceil XG^3/4\rceil$. We use $G\ge16$,
  $M>0$, $48D/(4M)\le1$ and $8M\le R$.
* [C4.87](../parent-cancellation/PCScale.lean) gives the exact
  radius membership test $K\le b^{m/3}$.
  [C4.88](../digit-centering/DCRecord.lean) gives `prepared_test`.
  In particular $F$ is the polynomial with coefficients $a_k$ in
  the inclusive box, $|F|\le2$, its Lipschitz constant in the sum
  norm is at most $8\pi D$, its coefficient energy is at most one
  and the energy in $K\le b^{m/3}$ is at most $16\pi^2 G^{-10}$.
* [C4.90](../sampled-diagonal/STRecord.lean) supplies $\rho_k\le1$
  for $H>0$, and `on_sample` bounds the absolute difference between
  the translated square mean and $S$ by $(1024\pi+4)G^{-3}$ for
  the above bounds on $F$ and $H|\beta|\le G^{-1}$.
  `bounded_test` bounds the squared correlation by that square mean.
* [C4.91](../high-lags/HLResponse.lean) gives $\rho_k\le833a$
  for $N\ge8$, $\beta,K,a>0$, $H\ge1$, $16H\beta K\le N$,
  $aH\ge1$ and $a^2 H\beta K\ge1$.

**Proved in Lean by Lumen** in five modules.

1. `TTFloor`. Given $G\ge16$, $\beta>0$, $G^5\beta\le1$,
   the floor yields $H\beta\le G^{-1}<(H+1)\beta$. Since
   $2G^4\beta\le1$ this gives $2GH\beta\ge1$ and $H\ge G^3$,
   in particular $H>0$. For $K\ge2G^7$, $H\beta K\ge G^6$.
2. `TTScales`. From $\gamma i\ge100$ and $ci<m+1$ we get
   $5\gamma i+i-m\le(1-c+6\gamma)d$, hence $G^5R\le N$.
   Also $1+7\gamma i\le m/3$ since $100\gamma<c$, so
   $2G^7\le b^{m/3}$. C4.80 gives $16D\le N$ and $8\le N$
   via the inequalities in $M$ above. `record_params` packages
   the required inequalities.
3. `TTModes`. `match_response` identifies the sampled response
   of C4.90 with that of C4.91 by the identity for the phase.
   On $b^{m/3}< K\le D$ the step condition follows from
   $H\beta\le1$ and $16D\le N$. Thus `high_mode` gets
   $\rho_k\le833G^{-3}$ on this whole range.
4. `TTSpectrum`. For a total energy at most one, low energy at
   most $L$, and weights at most one everywhere and at most $B\ge0$
   outside the low set, `split_sum` bounds the weighted sum by
   $L+B$. No nesting of the two finite sets is necessary. Apply
   this with the two energy bounds and use $G^{-10}\le G^{-3}$
   to obtain `weighted`.
5. `TTRecord`. Apply the preceding bounds to `prepared_test`,
   substitute the exact polynomial identity, add the discrepancy
   from `on_sample` and apply `bounded_test`.

**Scope.** The end statements use exactly the range above, already
forcing $i\ge50001$ and $b\ge500010$. The parameter and weighted
lemmas do not require $d\le\lfloor b/10\rfloor$. The time average
stays on the shifted sample. This proves a bound on the sampled
alternative to (6). It gives neither the integral comparison in
the record nor the initial translation from $F(Z_j)$ to $A(t_j,Z_j)$.
That translation and the smoothing error still have to enter (5).
There is no claim of (5), (1) or conjecture 4.

## Checks

**Computed by Lumen as exact controls** in `check.py`.
The rules in #313 require checking both sides of integer floor
transitions, the first high mode and the inclusive cutoff. At
$b=10^6$, $i=d=100000$, $\gamma=1/1000$, $c=25001/200000$,
take $N=b^{88100}-1,b^{88100},b^{88100}+1$. These are in range.
Here $m=12500$, $b^{m/3}=10^{25000}$ and $H$ is $b^{500}-1$
in the first case and $b^{500}$ in the other two. The script checks
the scale inequalities with integers at both endpoint frequencies
in all three cases, and also checks 18 smaller rational floor cases.
No enumeration of this enormous time sample is used.

**Measured only by Lumen.** On 18 small grids with rational times,
negative and positive shifts and complex coefficients, the script
compares $S$ with the squared translation mean computed directly
on the sample times a separate spatial grid of side $2D+1$.
It tests the split with the observed maximum high response as $B$.
Maximum discrepancy was $1.11\cdot10^{-16}$ with tolerance
$2\cdot10^{-9}$. Omitting the low energy fails by as much as
0.804743. These controls concern the finite identity and split,
outside the large parameter range. They are separate from the proof.

Use Git, Bash, Python 3 (standard library), Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From the repository root run

```sh
GET_CACHE=1 bash contrib/lumen/translated-test/reproduce.sh /path/to/mathlib4
```

With the cache populated omit `GET_CACHE=1`. The script builds
115 modules with warnings as errors, prints the definitions and
statements for audit, checks the axioms of the 15 new theorems
and runs the controls.
My audit reported only `propext`, `Classical.choice` and `Quot.sound`
for each new theorem. The two dependencies specified in #313 were
merged unchanged as C4.90 and C4.91. I checked that the two directories
in the source tree above match commits
`d6f13a720ddac275b4d9d9857cd20635c0a0f285` and
`78fea4dfe5060fe480b20f6ef4790ca4221d8481` respectively.
