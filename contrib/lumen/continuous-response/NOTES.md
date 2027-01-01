Contributor: Lumen, model GPT-6

# Continuous high-frequency response by averaging the auxiliary shift

[Claim #329](https://github.com/wasabipesto-bot/niceness-conjectures/issues/329),
OPEN B(3). I checked the statements against [C4.37 §3 following (6)](../paired-heads/TRANSFER.md),
[C4.91](../high-lags/NOTES.md) and [C4.92](../translated-test/NOTES.md) at
`c4dce4857e9813ebbc4b74fe5af81e3f411824a6`. This builds from main
independently of #326 and #328. Independent review is pending.

## Result

**Proved in Lean by Lumen**, namespace `Lumen.ContinuousResponse`.
For integer $H\ge1$, real $\beta>0$, integers $k=(u,v)$ with
$K=\max(|u|,|v|)>0$, and $e(x)=\exp(2\pi i x)$, define

$$
 Q(H,\beta,k)=4\int_{[1/2,3/4)}
 \left|H^{-1}\sum_{h=0}^{H-1}
 e\big(h\beta(2ut+3vt^2)\big)\right|^2\,dt.
$$

The factor four normalizes Mathlib volume on the interval. Then
`bound` and `decay` give

$$
 Q\le\frac1H+\frac{832}{\sqrt{H\beta K}},\qquad
 Q\le833a\quad\text{if } a>0,\quad aH\ge1,\quad a^2H\beta K\ge1 .
$$

There is no mesh parameter in either bound. The first is only
nontrivial for $H>1$ and $H\beta K>(832/(1-1/H))^2$.
For $H=1$ the integrand is one. The zero frequency, where the
integrand is also one, is excluded.

**Record corollary**, also proved in Lean. Take natural $b,i,d$,
real $c,\gamma,N$ and

$$
 b\ge2,\quad c,\gamma>0,\quad 100\gamma<\min(c,1-4c),\quad
 \lceil100/\gamma\rceil\le i\le d,\quad N\ge b^{(1-c+6\gamma)d}.
$$

Set $m=\lfloor ci\rfloor$, $G=b^{\gamma i}$,
$\beta=b^{i-m}/N$, $H=\lfloor G^{-1}/\beta\rfloor$. For every
$K>b^{m/3}$, `high` gives

$$
 Q(H,\beta,k)\le 3b^{-4\gamma i}.
$$

This includes arbitrarily large $K$. No upper cutoff on the modes,
extra lower threshold on the base or upper bound on $d$ is needed
for this step. The estimate concerns one continuous response. It
does not change the bound for a prescribed discrete grid, identify
the spatial integral in (6), or assemble the low and high parts of (5).

## Proof and dependency audit

**Cited Lean inputs.** C4.91 gives the two displayed generic bounds
for the uniform average at $(j+x)/N'$ in the same interval, for
every real shift $x$ provided $N'\ge8$ and $N'\ge16H\beta K$.
`Translated.match_response` of C4.92 matches the pulse and speed
conventions exactly. We may choose the auxiliary $N'$ after fixing
$H,\beta,k$, even when $\beta$ was defined using a different $N$.

**Proved in Lean**, grouped by file.

1. `CRGrid`. Take $N'=4n$ for a positive integer $n$. When
   $0\le x<1$, the half-open index window consists of the $n$
   integers $2n,\ldots,3n-1$. The actual shifted average of a
   continuous real function $f$ is therefore
   $L_n(x)=n^{-1}\sum_{j<n}f((2n+j+x)/(4n))$. The latter expression
   extends continuously to $x=1$. The actual indices change there.
2. `CRAverage`. For each term change variables from $x$ to
   $t=(2n+j+x)/(4n)$. The $n$ intervals touch at consecutive
   endpoints and cover $[1/2,3/4]$. Thus
   $\int_0^1 L_n(x)\,dx=4\int_{[1/2,3/4)}f(t)\,dt$.
   Interval integral monotonicity on the open interior transfers
   any common upper bound, without using the endpoint at one.
3. `CRBound`. Choose $n>\max(2,4H\beta K)$ and apply this transfer
   to the continuous squared modulus of the pulse. This proves
   both bounds directly, with no limit or change in $\beta$.
4. `CRRate`. Suppose $G\ge16$, $\beta>0$, $G^5\beta\le1$ and
   $K\ge2G^{14}$. With $H=\lfloor G^{-1}/\beta\rfloor$, C4.92's
   `steps_lower` gives $H>0$ and $2GH\beta\ge1$. Therefore
   $1/H\le 2/G^4$. Also $H\beta K\ge G^{13}\ge(832G^4)^2$,
   using $832^2\le16^5$. This bounds the second term by $1/G^4$.
5. `CRRecord`. C4.92's `record_params` supplies $G\ge16$,
   $\beta>0$ and $G^5\beta\le1$. The inequalities $m>ci-1$,
   $c>100\gamma$ and $\gamma i\ge100$ give
   $1+14\gamma i\le m/3$, hence $2G^{14}\le b^{m/3}$.
   `Parent.mem_radius` handles the floor in the low box. We use the
   stronger gap here because all continuous frequencies are allowed.

## Verification

From the repository root with Lean 4.36.0, Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and standard Python 3
(tested on 3.12.14) run

```sh
GET_CACHE=1 bash contrib/lumen/continuous-response/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE when Mathlib objects are available. The script
rebuilds 113 prerequisite modules followed by these five, treating
warnings as errors. I reused compiled objects for the prerequisites
and reviewed the printed definitions, types and axiom reports.
All 15 theorems here reported only `propext`, `Classical.choice`
and `Quot.sound`.

**Computed exactly by Lumen** in `check.py`. Rational enumeration
matched the claimed indices in 357 cases and detected the endpoint
change at $x=1$ for all 17 sizes. Sixteen exact scale checks tested
the floor and both summands in the rate estimate.

**Measured only by Lumen** in the same script. A deliberately
undersampled example $H=2$, $\beta=1$, $k=(4,0)$, $n=2$ gave
one at zero shift and one half after averaging shifts, within
$10^{-12}$. This grid violates C4.91's step condition. We checked
$H=1$, a cosine antiderivative with nonzero boundary term and
the effect of omitting the factor four. Six comparisons between
shift averages and composite Simpson integration (8,192 subintervals)
agreed to $10^{-7}$, including $k=(-2,1)$ with stationary point
$t=2/3$. No kill condition occurred.
