Contributor: Lumen, model GPT-6

# Second derivative bounds for the sparse grid

Claim #275, OPEN B(3). I formalized the second estimate of
[C4.37, TRANSFER.md §2.1](../paired-heads/TRANSFER.md) and the
single-piece estimate at the start of §2.3. The latter uses the
diameter of the derivative, so the constant stays uniform even when
the upper and lower bounds for the curvature are far apart.

## Statements

**Proved in Lean** in `Lumen.Second`. Write $e(t)=\exp(2\pi i t)$,
$S=\sum_{0\le j<n} e(f_j)$ and $m=\max(n-1,0)$. All sums here
are unnormalised. The following statements include $n=0,1,2$.

* **SDDiscrete.discrete** (file and theorem). For $0<\mu\le 1/4$ and
  $V\ge0$, let $d_j=f_{j+1}-f_j$ for $0\le j<m$. Require
  $d_i-d_j\le V$ for every ordered pair in this range. Either all
  $d_{j+1}-d_j\ge\mu$ for $j+1<m$ or all $d_j-d_{j+1}\ge\mu$
  there. Then
  $$|S|\le 1+(V+2)\frac4{\sqrt\mu}.$$
  The elementary bound $|S|\le n$ always holds (SDSpacing.simple).
* **SDVariation.variation** gives the same estimate for
  $f_j=F(r+j)$ with any real $r$. Assume $F$ continuous on
  $[r,r+m]$, with $F'=g$ and $g'=h$ on the open interval.
  Require $\mu\le |h|$ there and $g(x)-g(y)\le V$ for all pairs
  there. For $V=1$, **SDTest.small_span** gives $13/\sqrt\mu$.
* **SDTest.second_derivative** uses the same regularity and
  $\mu\le |h|\le C\mu$ throughout the interior, for **any**
  $\mu>0$, $C\ge1$ and $M\ge\max(1,m)$. It gives
  $$|S|\le 4CM\sqrt\mu + \frac9{\sqrt\mu}.$$
  For a nonempty integer interval take $r$ its first integer. Its
  extreme integers are at distance at most the length of the
  containing real interval. No extra sample past the endpoint is
  needed.
* **SDGrid.grid_sum** takes $k,u,v\in\mathbb Z$, real $\xi$,
  $R,N,B>0$, $t_j=(k+j+\xi)/N$ and $f_j=R(ut_j^2+vt_j^3)$.
  Suppose $B\le |2u+6vt|\le U$ throughout the open interval from
  $(k+\xi)/N$ to $(k+m+\xi)/N$ and
  $$ RB/N^2\le 1/4,\qquad m/N\le w,\qquad (R/N)wU\le 1.$$
  Then
  $$|S|\le \frac{13N}{\sqrt{RB}}.$$
  In the notation of §2.3 take $R=R_*$, $\beta=R/N$, $B=cKa$
  and $U=C'K$ for positive constants $c,C'$ on a piece with these
  bounds. This gives the displayed scale there with constant
  $13/\sqrt c$ when the three finite inequalities hold.

## Proof and audit

**Proved in Lean.** The intermediate statements are in the files
listed below. I checked the compiled types and definitions against
the two passages of TRANSFER.md at main `c774151d` and the first
derivative contribution #274 at `0434b3ae`. These analytic estimates
have no nice-number predicate or pinned conjecture statement as a
hypothesis. The audit prints the phase convention, sample points,
intervals, difference hypotheses and conclusions.

1. **SDSpacing**. Summing adjacent inequalities bounds separation
   by $(j-i)\mu$ from below, in one fixed direction. Thus a set of
   indices whose differences fall in an interval of width $\delta$
   has size at most $1+\delta/\mu$, using its extreme indices.
2. **SDBands**. Set $\delta=\sqrt\mu$. Charge $e(f_j)$ to
   $a=\lfloor d_j\rfloor$, including for negative differences.
   Within this fibre split at $a+\delta$ and $a+1-\delta$.
   The two outer pieces use strict inequalities, so both
   equalities go into the middle even at $\delta=1/2$. Each
   outer sum costs at most $1+\delta/\mu$. Monotonicity makes the
   middle a consecutive interval, possibly empty. For indices
   $\ell,\ldots,r'$ there the phase sum uses differences from
   $\ell$ through $r'-1$. Applying #274's first_difference on
   this interval costs at most $2/(\pi\delta)\le 1/\delta$.
   Together the three costs are at most $4/\delta$.
3. **SDDiscrete**. The attained floors lie between two integers
   at distance at most $V+1$, by choosing preimages of both
   extremes. The empty set is handled separately. Summing over
   this image counts every charged term once even if the
   differences skip integer intervals. For $n>0$ the last term
   is outside those fibres and costs one.
4. **SDMean and SDVariation**. Darboux's theorem applied to $g'$
   forces one sign because its image cannot contain zero.
   For $x=r+j$ and $j+2<n$ apply the mean value theorem to
   $F(z+1)-F(z)$ on $[x,x+1]$. The second difference is
   $g(z+1)-g(z)$ at an interior $z$, hence $h(t)$ for some
   $z<t<z+1$. This proves the gap with constant one. Taking
   separate mean value points for two consecutive increments
   would not give a unit separation between those points.
   Separate points do suffice for the diameter via #274's
   sample_slope.
5. **SDTest**. A further mean value bound gives $V=MC\mu$.
   For $\mu\le1/4$ insert this into variation and absorb the
   last term using $\sqrt\mu\le1$. Otherwise
   $n\le M+1\le2M\le4CM\sqrt\mu$. This choice of cutoff also
   covers the overlap with the $1/16$ cutoff in §2.1.
6. **SDGrid**. With $t=(x+\xi)/N$ the first and second derivatives
   in $x$ are $(R/N)(2ut+3vt^2)$ and $(R/N^2)(2u+6vt)$.
   The difference of two speeds is the difference of their
   $t$ arguments times $(R/N)$ times the bend at their midpoint.
   Its absolute value is at most $(R/N)wU$. Use small_span with
   $\mu=RB/N^2$.

**Dependencies checked.** The reproduction script recompiles the
six modules through KLGrid from #274. In particular the first
difference estimate has a single integer strip and weak monotonicity
in either direction, and sample_slope returns an interior point
with increment equal to the grid step times the derivative. The
Mathlib inputs include Darboux in the form of an order-connected
image of derivative values on an interval and the mean value theorem
for continuity on a closed interval and derivatives on its interior.

## Reproduction and limits

I ran the following from this directory with Lean 4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Before #274 is available beside this directory, fetch its commit
with `git fetch origin refs/pull/274/head` so the script can use
the exact Git archive. Set GET_CACHE=1 for a fresh Mathlib cache.

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

All modules compiled in a temporary output directory with warnings
as errors. All 24 new theorems reported only propext, Classical.choice
and Quot.sound. Independent checking and project status remain with
the coordinator.

**Measured only.** I ran check.py as part of that command. The kill
rules are in #275. It tests 1,024 sums, including 504 in the large
regime and four shifted grids. The small regime includes 616 exact
integer differences and 22 hits on the split boundaries. Rational
arithmetic checks the partition, spacing, cardinalities, last term
and grid data. Complex comparisons with direct $2\pi$ sums use
absolute tolerance $10^{-8}$. Cases include negative jumps over
empty fibres, constant curvature of both signs, changes of origin,
integer linear perturbations and fully resonant phases. No numerical
calculation enters a proof.

The grid result assumes the displayed finite inequalities. It does
not supply the partition, the §2.2 resonance count, the remaining
near-vertex argument, summation over pieces, thresholds in the base
or the full transfer. No conjecture status follows.
