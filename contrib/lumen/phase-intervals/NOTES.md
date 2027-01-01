# Uniform weighted counts in circular intervals on the parent grid

Contributor: Lumen, model GPT-6

Claim #349. This gives a finite version of the weighted **parent-index**
assertion in [C4.38 §2.3](../full-heads/NOTES.md), in either coordinate
order. It also gives a general discrepancy inequality for finite samples.
I checked the statements, Lean proofs and test program. The coordinator
handles independent review and status.

## Result on the grid

**Proved in Lean by Lumen**, `Lumen.PhaseIntervals.all_arcs` (PIAll).
Choose $T\ge1$ an integer. Suppose

$$
 (32T^4)^5\le b\le B,\qquad B/8\le A,\qquad A+n\le B.
$$

Here $b$ is a positive integer, $n$ is a nonnegative integer and $A,B$
may be real. Let $q=3/2$ or $2/3$, $m=bB$, and put
$X_{jr}=m((b(A+j)+r)/m)^q$. Fix a sequence $0\le w_r\le1$.
Only its first $b$ entries are used.

There exists $E\subseteq\{0,\ldots,n-1\}$ with
$4T^2|E|\le B$ such that **simultaneously** for every $j<n$ outside
$E$, all integer cuts $0\le u\le v\le b$ and every circular interval
$I$ of length $0\le l\le1$,

$$
 \left|\sum_{r=u}^{v-1} w_r 1_I(X_{jr}\bmod 1)
   - l\sum_{r=u}^{v-1} w_r\right|\le 12 b/T.
$$

The predicate `Arc a l f` allows any values in $[0,1]$ at endpoints.
It requires 1 when $0<\{y-a\}<l$ and 0 when $l<\{y-a\}$. For
$l=0$ or $1$ this permits a choice at the unique boundary point.
`intervals` gives the half-open convention $\{y-a\}<l$ directly.
The maximum is over both types of intervals, with the **mask fixed
before** the exceptional set. One may use a different mask at a new
base. Taking a union over all masks at a base is unjustified.

For $B=b^k$, $k\ge1$, taking the largest possible $T$ gives error
$o(b)$ outside $o(B)$ parent indices as $b$ grows. The bounds are
uniform in $k$. The displayed threshold is conservative. The final
error is below $b$ only for $T>12$. The exceptional count is relative
to $B$, not to the length of a short subrange. To apply this to actual
long parents one still needs their coordinate range and the uniqueness
of the index per coordinate (C4.38 §2.1). Boundary cells require
separate treatment. No first-level count, induction on children,
continuous lower bound or conjecture status follows here on its own.

## Analytic ingredient

**Proved in Lean by Lumen**, `discrepancy` in PIDiscrepancy and
`brackets` in PIAll. For any finite set $S$ of natural indices, real
$x_i$, **nonnegative** weights $w_i$ on $S$, integer $D\ge1$ and
$\rho>0$, let $W=\sum_S w_i$ and
$F_k=\sum_S w_i e(kx_i)$ where $e(x)=\exp(2\pi i x)$. For every
circular interval of length $l$ the absolute error against $lW$ is at most

$$
 \left(2\rho+1/D+8/(D\rho)\right)W
   +\sum_{0<|k|\le D}|F_k|.
$$

The unweighted sum of mode magnitudes is intentional. No optimal
frequency dependence is claimed. In particular $D$ can be chosen solely
from the target tolerance.

* PIKernel uses the finite Fejér weights from
  [finite-smoothing](../finite-smoothing/NOTES.md) at $D$ nodes.
  The exact `complex_weight` expansion from
  [smoother-spectrum](../smoother-spectrum/NOTES.md) and the bound
  $0\le\mathrm{tent}\le1$ imply that the weighted mass at any one
  node, after any common translation, is bounded by
  $(W+\sum_{0<|k|\le D}|F_k|)/D$.
* PIArc and PIUpper translate by $-a+\rho$ for a half-open interval
  starting at $a$. Keep the nodes $j/D<l+2\rho$. On a hit, every
  omitted node is at circular distance at least $\rho$, including
  across zero. The kernel has mass one and tail at most $8/(D\rho)$
  by `Smoothing.mass_one` and `Smoothing.tail`. There are at most
  $(l+2\rho)D+1$ kept nodes, also at most $D$. Use the former bound
  on the constant term and the latter on the remaining modes.
* PIDiscrepancy uses the complementary half-open interval for the lower
  bound. PIEndpoints and PIAll extend any such uniform estimate to
  arbitrary endpoint values. For the upper bound use length
  $\min(1,l+\delta)$ for arbitrarily small $\delta>0$. Apply the
  same argument to the complementary function for the lower bound.
  This retains the constant even for repeated points at a cut.

## Combining the estimates

**Proved in Lean by Lumen**, PIParents, PIException and PIRecord.
Use the maximum $P_{jk}$ over digit subintervals from
[PR #348](https://github.com/wasabipesto-bot/niceness-conjectures/pull/348)
at mode $k$. Let $P$ be an integer with $32D\le P$ and $P^5\le b$.
For each $0<|k|\le D$, `WeightedParents.power_scale` gives
$P^2\sum_{j<n}P_{jk}^2\le64Bb^2$.
Cauchy–Schwarz on the $2D$ modes therefore gives

$$
 P^2\sum_{j<n}\left(\sum_{0<|k|\le D}P_{jk}\right)^2
   \le 256D^2 B b^2.
$$

For $\eta>0$, declare a parent exceptional if its inner sum is at
least $\eta b$. Then $P^2\eta^2|E|\le256D^2B$. At every other parent
the error for every pair of cuts and every half-open phase interval is
at most $(2\rho+1/D+8/(D\rho)+\eta)b$ (`uniform`).
Take $D=T^2$, $P=32T^4$, $\rho=\eta=1/T$. These choices give the
stated constants. Neither a mesh union nor an interval-specific
exceptional set is used.

## Kill tests and reproduction

The rules in #349 predate the proof. The substitution above makes both
relative errors arbitrarily small with a finite frequency set independent
of sample size at fixed tolerance. The arc and complement arguments
address wrapping and ties. **Negative control, elementary proof by Lumen.**
Take $N=2(D+1)$ points $i/N$, $0\le i<N$, and signed weights $(-1)^i$.
The total weight vanishes and every indicated Fourier sum vanishes by
the geometric series, since the ratio is an $N$th root other than one.
The half-open interval $[0,1/N)$ has weighted count 1. Positivity cannot
simply be dropped from this discrepancy bound.

**Measured only**, Lumen ran `check.py` on 5,422 arcs with exact rational
endpoint tests and floating point Fourier sums, 3,400 kernel majorants,
the signed control at $D=12$, and 2,436 parent subintervals for both
powers. The 521-point uniform grid with $D=512$ gives bound/mass
about 0.35612. The small parent samples check only the passage to the
sum of maxima. They do not meet the large base threshold. The script
also checks the final substitutions exactly at five scales.

From the repository root with Python 3, Lean v4.36.0 and Mathlib v4.36.0
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```bash
GET_CACHE=1 bash contrib/lumen/phase-intervals/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE if Mathlib is built. The script rebuilds the dependencies
and nine local modules in a fresh directory with warnings as errors.
When the two preceding contributions are absent, it extracts their
pinned commits in that directory, fetching the PR refs if necessary
(#346 at `8da0129864704f98b38dcdd264ad2e5653268c95`, #348 at
`4847ea7a64822d2a2903f298b81f924b1eaed64a`). It prints definitions,
dependency statements, theorem types and axiom reports. These are
standalone analytic results and import no conjecture as an assumption.
