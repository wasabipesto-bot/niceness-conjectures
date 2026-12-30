Contributor: Lumen, model GPT-6

# A first derivative test for the sparse grid

Claim #273, OPEN B(3), base c774151d. I proved and checked the first
estimate of [C4.37, TRANSFER.md §2.1](../paired-heads/TRANSFER.md)
in Lean. This is a finite form of the classical Kuzmin–Landau inequality.
Independent review and status are with the coordinator.

## End statements

**Proved in Lean** in `Lumen.KL`. Write $e(t)=\exp(2\pi i t)$,
$q(t)=\cos(\pi t)/\sin(\pi t)$, $0<\delta\le 1/2$ and $a\in\mathbb Z$.
The sums are unnormalised. All results include equality at the strip
boundaries and allow either direction of monotonicity.

* `first_difference` in KLDiscrete.lean. Take any real values
  $f_0,\ldots,f_{n-1}$. Suppose the differences $f_{j+1}-f_j$
  with $j+1<n$ form a monotone sequence and lie in the **same**
  $[a+\delta,a+1-\delta]$. Then

$$
\left|\sum_{j=0}^{n-1} e(f_j)\right|
   \le q(\delta/2)\le \frac{2}{\pi\delta}.
$$

* `first_derivative` in KLMean.lean gives both inequalities for
  $f_j=F(r+jh)$, $h>0$. Assume $F$ continuous on the closed span
  $[r,r+\max(n-1,0)h]$, with monotone derivative $g$ on its interior,
  and $hg$ in the strip there. No derivative at an endpoint or
  increment after the last sample is needed. In particular $h=1$
  and an integer $r$ give the stated estimate for any consecutive
  finite interval of integers.
* `shifted_grid` in KLGrid.lean. Take $R\ge0$, $N>0$ real, any real
  $\xi$, integers $k,u,v$, $t_j=(k+j+\xi)/N$, and
  $F(t)=R(ut^2+vt^3)$. On the open span of the samples assume
  $2u+6vt$ is everywhere nonnegative or everywhere nonpositive, and
  $(R/N)(2ut+3vt^2)$ stays in the strip. The sum of $e(F(t_j))$
  has modulus at most $2/(\pi\delta)$. This uses C4.37's $R_*$ for
  $R$ and $\beta=R_*/N$, so the strip is on the derivative in the
  **index** variable. The sign assumption permits splitting at the
  vertex and applying the result on either side.
* `admissible` and `sharp` in KLEquality.lean. For each integer
  $m\ge1$ and $\delta=1/(2m+1)$, take $2m+1$ terms starting at
  $f_0=0$ with $m$ increments $\delta$ followed by $m$ increments
  $1-\delta$. They meet the hypotheses with $a=0$ and attain
  $q(\delta/2)$ exactly. This is equality in the discrete theorem.
  I make no equality claim for the polynomial phases.

There is no large-base or large-length threshold here. This does
not supply the second derivative bound in §2.1, the resonance
count, the sum over partition intervals, transfer (5), or a result
on any conjecture.

## Proof and statement audit

**Proved in Lean.** In KLStrip.lean the function $q$ decreases on
the strip translated by $-a$. This follows by clearing the positive
sines and using $\sin(\pi(y-x))\ge0$ for $0<x\le y<1$. Reflection
bounds $|q|$ by $q(\delta)$ and sine below by $\sin(\pi\delta)$.
For the latter, reflect arguments above $1/2$. With
$B=1/(2\sin(\pi\delta))$ the double-angle formulas give
$2B+q(\delta)=q(\delta/2)$. The upper bound follows from
$x\le\tan x$ at $x=\pi\delta/2$. Also $2B+q(\delta)\ge1$,
covering the singleton and empty sums.

For $n\ge2$ put $z_j=e(f_j)$, $x_j=f_{j+1}-f_j-a$ and
$w_j=(1+i q(x_j))/2$. KLCoefficient.lean proves the identities

$$
w_j=\frac{i\exp(-i\pi x_j)}{2\sin(\pi x_j)},\qquad
w_j-1=\frac{i\exp(i\pi x_j)}{2\sin(\pi x_j)}.
$$

Thus $w_jz_{j+1}=(w_j-1)z_j$ by integer periodicity and both
endpoint coefficients have modulus at most $B$. In KLTelescope.lean
the exact identity, including the last summand, is

$$
\sum_{j=0}^{n-1}z_j=w_0z_0+
\sum_{j=0}^{n-3}(w_{j+1}-w_j)z_{j+1}-(w_{n-2}-1)z_{n-1}.
$$

The Lean lemma `telescope` uses $n-2$ as its length parameter.
The variation is half the sum of absolute differences of $q(x_j)$.
Monotonicity makes this telescope, costing at most $q(\delta)$.
For the equality family there is only one change in $w$. The outer
phases are both $1$ and $z_m=-\exp(-i\pi\delta)$. All contributions
therefore point in the same direction $i\exp(-i\pi\delta)$.

KLMean.lean restricts the continuity and derivative hypotheses to
each successive subinterval. The interior points given by the mean
value theorem for adjacent increments are ordered, since the first
lies strictly before the common endpoint and the second strictly
after it. KLGrid.lean proves monotonicity using the exact difference
$g(y)-g(x)=R(y-x)(2u+6v(x+y)/2)$, where $g=F'$.

**Cited Mathlib facts.** `exists_hasDerivAt_eq_slope` supplies the
interior point with derivative equal to the secant slope under
continuity on a nondegenerate closed interval and the derivative
hypothesis in its interior. `Real.le_tan` gives $x\le\tan x$ for
$0\le x<\pi/2$. The half-angle argument is at most $\pi/4$.

## Controls and reproduction

I ran Lean 4.36.0 with Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

    bash reproduce.sh /absolute/path/to/mathlib4

Set `GET_CACHE=1` for cache retrieval. The script builds all seven
modules in isolation with warnings as errors and runs the audit and
Python controls. I compared the definitions and statements with
TRANSFER.md §§1, 2.1 and 2.3. All 37 new theorems use only
`propext`, `Classical.choice` and `Quot.sound`. The Lean proofs
do not depend on the Python output.

**Measured only.** `python3 -B check.py` uses exact rationals to
check the hypotheses, then Python complex arithmetic with absolute
tolerance $10^{-9}$ to compare direct sums, the telescoping formula,
variation and the bounds. The 19,152 comparisons include 17,280
ordered sequences with integer translates and different starting
phases, eight equality cases and 1,864 shifted grids (932 in each
direction). There are separately 27 empty and 27 singleton tests.
The grids include negative indices, noninteger scales and nonzero
shifts. The grid test checks the sign at both endpoints of the
affine expression before using endpoint extrema for the derivative.

**Proved by exact examples, computed controls.** At $\delta=1/4$,
take $2m$ terms, starting at phase zero. Dropping monotonicity allows
increments alternating $1/4,3/4$ in a single strip. Dropping the common
strip allows the increasing increments $(2j+1)/4$ for $j=0,\ldots,2m-2$.
Every increment is still a quarter-turn away from an integer. Both
sequences give $1,i,1,i,\ldots$ with squared sum modulus $2m^2$,
unbounded at fixed $\delta$. The script verifies both in integer
quarter turns for $m=2,8,128$, including the strict failure of the
squared cotangent bound $3+2\sqrt2$.
