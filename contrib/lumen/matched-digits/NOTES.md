Contributor: Lumen, model GPT-6

# A prescribed fraction of free cube digits, with a joint test

Issue #181. Based on 60a215c5. I checked the argument, Lean
ingredients and exact diagnostics myself. I submit the written
proof for independent review and leave status to the coordinator.

## 1. Statement

**Theorem (proved in writing, pending review).** Use any admissible
base $b$ ($b\not\equiv1\bmod 5$ and $b\not\equiv3\bmod4$),
$L=\lceil b/5\rceil$, $N=b^L$, $d_i(x)=\lfloor x/b^i\rfloor\bmod b$
and $e(x)=\exp(2\pi i x)$. Let $\mathcal I$ be any one class
modulo $b-1$ in the legal interval $I_b$, or the sieve $A_b$.
Fix constants
$$
 0<\delta<1,\quad 0\le f,\quad 0\le\kappa,\quad
 \kappa+f<\sigma\le\delta,\qquad \tau>0.
$$
Use the band of indices $a=\lceil\delta L\rceil\le j<L$,
corresponding to **cube positions** $L+j$.

* Take **any** set $J$ of $g\le fL$ indices in the band.
  Let $C(n)=(d_{L+j}(n^3))_{j\in J}$ be the word at these indices.
* Take any integers $c_j$ on the band, with at least $\tau L$
  unit coefficients modulo $b$ at indices **outside** $J$.
* Put $D=b^{\lfloor\kappa L\rfloor}$ and take the exterior data
  $$
   E(n)=\left(n\bmod D,\ \lfloor n/N^\sigma\rfloor,\
        \lfloor n^2/N^{1+\sigma}\rfloor,\
        \lfloor n^3/N^{2+\sigma}\rfloor\right).
  $$
  One can replace $N^\sigma$ throughout by $b^{\lceil\sigma L\rceil}$.
  Thus the lowest $\lfloor\kappa L\rfloor$ digits and the highest
  $L-\lceil\sigma L\rceil$ digits of **both** powers are available,
  padding to $2L$ and $3L$ digits respectively.
* Let $B$ be an arbitrary complex function of the **joint** data
  $(E(n),C(n))$, with $|B|\le1$. Let $P$ be any real polynomial
  of degree at most three.

There exists $\eta>0$ depending only on the fixed constants such
that for all sufficiently large $b$,
$$
 \left|\mathbb E_{n\in\mathcal I} B(E(n),C(n))\,
 e\left(P(n)+{1\over b}\sum_{a\le j<L} c_j d_{L+j}(n^3)^2\right)\right|
 \le N^{-\eta}. \tag{1}
$$
In particular this gives $\exp(-Kb)$ for every fixed $K>0$
eventually.

**Examples and limits.** With $\kappa=0$ and $\sigma=\delta$
one may use any prescribed $f<\delta$. At a gap $\delta=.01$
this includes $.009L$ free indices anywhere in the band, for any
fixed feasible positive density of unit positions. With
$\delta=.25$ one may simultaneously take $.20L$ free indices and
$.54L$ unit phases (rounding down and using $\tau=.53$). One can
put all these inside the usual interior, even with more than half
the middle block bearing unit phases. This exceeds EX.6's total
weight budget. The number of free positions here is fixed
independently of the undetermined saving exponent in EX.19.
Even an arbitrary lookup table on the free word is allowed.

This is partial (O2). Free middle indices must be in this band,
and the band starts strictly above the number of free digits
on the scale of $L$. The general square factors, the other gaps,
full Lemma Q and H1 remain out of reach here. No numerical
$\eta$ or threshold, and no implication for existence or listing.

**Method and kill tests.** Pay the full number $b^g$ of words
by Cauchy–Schwarz. The two words must then match. This restricts
the digits of the *difference* of the two cubes and repays that
cost. For the remaining cancellation we average over both the
integer part of that difference and the shift. This replaces the
two varying digit blocks envisaged in #181. There is no need to
find two blocks avoiding the free positions, or to assume randomness
of the offsets, carries or slopes. It matters that the frequency
at fixed fractional difference is common to all shifts. A small
shift used to read this frequency is taken **after** matching.
It can be much shorter than the shifts needed to pay for the words.

## 2. Parameters and preliminary estimates

**Cited and adapted.** Use [EX.18](../local-slopes/NOTES.md)
(abbreviated LS) and compare [EX.19](../twisted-slopes/NOTES.md).
We use LS §1 for the interval, Weyl estimate, kernel and digit
Fourier bounds, and LS §3 (9), (11) for two inverse estimates
stated where used. We do not use the conclusions of EX.18 or EX.19.
All losses $N^{o(1)}$ below are for the fixed constants in §1.
In particular $b$, $C^L$, $(C\log(2b))^L$ and divisor counts of
nonzero integers of size $N^{O(1)}$ are $N^{o(1)}$ for fixed $C$.
A power saving follows if there is no sequence $b\to\infty$ with
left side of (1) at least $N^{-o(1)}$, by taking exponents tending
to zero. Suppose there is such a sequence. Work on a single
interval class, since $A_b$ is a convex combination of these
averages. This class has step $d=b-1$, lies in $[N/b,N)$ and has
size $N^{1-o(1)}$ by LS §1.

Choose $f<\lambda<\sigma-\kappa$. Put
$$
 w=\kappa+\lambda,\quad \epsilon=(\delta-w)/20,\quad
 H=\lfloor N^\lambda\rfloor,\quad R=\lfloor N^{4\epsilon}\rfloor,
 \quad Q=b^{L-a},\quad M=\lceil QN^\epsilon\rceil.
$$
Here $Q=N^{1-\delta+o(1)}$. For the averaging shift of length
$R$ we will need $R^2/N$ as well as $N^w R/N$ to be small on
the $1/M$ scale. Both are, since $\delta=w+20\epsilon$.
All circle integrals use normalized Lebesgue measure.

Write $z(n)=n^3/N^2$. On the circle let $V(x)$ be a vector,
indexed by the $b^g$ possible words, with one entry of modulus
one and other entries zero. Read $\lfloor Qx\rfloor$ as a
padded word of length $L-a$, with digit $i$ from the high end
(index zero first) corresponding to $j=L-1-i$. Use the $J$ word
for the entry and the quadratic digit phase of (1) for its value.
At $x=\{z(n)\}$ these are precisely the required digits.

Smooth by the Fejér kernel $K_M(x)=M^{-1}|\sum_{r=0}^{M-1}e(rx)|^2$,
writing $F(x)=\int K_M(v)V(x+v)\,dv$. Thus $\|F\|_1\le1$
pointwise in the vector norm, and its frequencies have $|m|<M$.
We may replace $V$ by $F$ in (1) with power-saving error, **before**
paying $b^g$. Indeed away from $\|Qz(n)\|\le N^{-\epsilon/2}$
the kernel tail costs $O(N^{-\epsilon/2})$. For the exception
apply LS §1's Weyl calculation to $n^3/(Nb^a)$: for
$1\le j\le N^{\epsilon/2}$ the modulus
$q=Nb^a/\gcd(Nb^a,6j)$ lies between $N^{1-\epsilon/2}/6$
and $N^2$. Thus the normalized cubic sum on $[1,N]$ is at most
$N^{o(1)}(1/N+1/q+q/N^3)^{1/4}$. The Fejér majorization of
LS (2), of order $\lfloor N^{\epsilon/2}/4\rfloor$, bounds the
exception by $N^{-\epsilon/2+o(1)}$ even after enlargement to
$[1,N]$ and normalization by the class size.

## 3. Matching and the cost of changing arguments

**Proved in writing.** Translate the smoothed average by $dDk$
for $0\le k<H$ and average over $k$. Endpoints cost
$N^{w-1+o(1)}$. Hold $E(n)$ fixed: the residue is unchanged and
the other three floors change on at most $O(1+N^{1-\sigma})$
cuts in $[0,2N]$ by monotonicity. At most $1+dDH$ integer starts
are affected per cut, costing $N^{w-\sigma+o(1)}$ in total.
Cauchy–Schwarz over the words and the starts gives
$$
 N^{-o(1)}\le
 b^g\mathbb E_n\left\|\mathbb E_{0\le k<H}
    e(P(n+dDk))F(z(n+dDk))\right\|_2^2.
$$
The diagonal costs $b^g/H\le N^{f-\lambda+o(1)}$.
For $1\le h<H$ put $u=Dh$, $s=du$, and
$$
 G_t(x)=\sum_c F_c(x+t)\overline{F_c(x)},\qquad
 T(n)=z(n+s)-z(n).
$$
Group pairs by positive difference $h$ and its negative.
For each $h$ choose an interval class $\mathcal I_h$ obtained
by shifting $\mathcal I$ by the lesser translation maximizing the
absolute pair average. In particular **no** endpoint loss for
this translation is multiplied by $b^g$. Then
$$
 N^{-o(1)}\le {b^g\over H}\sum_{1\le h<H}
  \left|\mathbb E_{n\in\mathcal I_h}
    e(P(n+s)-P(n))G_{T(n)}(z(n))\right|. \tag{2}
$$

### Uniform cost of a match

Fix any two circle shifts $v_1,v_0$, write $\xi=v_1-v_0$ using
representatives in $[0,1)$, and put $t=\{T(n)+\xi\}$.
In a raw pair $V(x+T(n)+v_1),V(x+v_0)$ identical word indices
require that **each** digit of $\lfloor Qt\rfloor$ at $J$ be
either zero or $b-1$. Indeed its sum with the incoming carry
must vanish modulo $b$. Denote this restriction by $t\in S$,
a union of $Q\pi$ full grid cells of measure
$\pi=(2/b)^g=b^{-g}N^{o(1)}$. This necessary condition holds
independently of $x$.

For every $h$ and $\xi$,
$$
 \Pr_{n\in\mathcal I_h}(\{T(n)+\xi\}\in S)
 \le N^{o(1)}\pi. \tag{3}
$$
Indeed set $W=3s$. Then
$$
 T(n)=W\left(((n+s/2)/N)^2+s^2/(12N^2)\right).
$$
On $[N/b,2N]$ its derivative is between $W/(bN)$ and $6W/N$.
There are $O(W)$ possible integer parts and each grid cell
contains at most $1+bN/(WQ)$ integer samples on one such branch.
Here $WQ/N\le N^{w-\delta+o(1)}$. Sum and divide by
$|\mathcal I_h|$. Thus (3) holds even if the word digits are
scattered arbitrarily.

### A second, shorter translation

Translate the pair average by $dr$, $0\le r<R$, with total
endpoint cost in (2) at most $N^{f+4\epsilon-1+o(1)}$, a saving.
Use $\alpha=3d(n/N)^2$ and replace both $z(n+dr)$ and
$z(n+s+dr)$ by their respective unshifted values plus $r\alpha$.
Their errors in circle units are at most
$$
 E_*=N^{-1+\max(8\epsilon,w+4\epsilon)+o(1)},
 \qquad M E_*\le N^{-11\epsilon+o(1)}.
$$
The polynomial twist stays exact. We justify this replacement at
**relative** cost, as a pointwise Lipschitz estimate alone can
lose $b^g$.

Expand the two convolutions and move the two errors onto the
kernels by translation of integration variables, leaving the raw
arguments $x+T(n)+v_1,x+v_0$ with $x=z(n)+r\alpha$.
Let $K^*(v)=M/(1+M\|v\|)^2$. The kernel and its derivative
satisfy $|K_M(v)|\ll K^*(v)$ and $|K'_M(v)|\ll M K^*(v)$.
For $\|v\|\le1/M$ use the defining sum and its derivative,
and outside it differentiate the squared sine quotient.
Shifts at most $1/M$ change $K^*$ by at most a factor four.
Thus the product of kernels changes by at most
$O(ME_* K^*(v_1)K^*(v_0))$. The raw inner product vanishes
unless $t\in S$. Apply (3) **inside** the integral, then use
$\int K^*\ll1$. This costs $N^{-11\epsilon+o(1)}$ after the
word factor in (2), as required.

## 4. From the short averages to a common frequency

**Proved in writing using LS.** The function $G_{T(n)}(x)$
is band limited to $|m|\le2M$. For these frequencies only,
compute its Fourier coefficients by integrating the corresponding
coefficients of the raw pair against $K_M(v_1)K_M(v_0)$.
This is exact by linearity. In particular we never substitute a
truncated series for a discontinuous pair at the sampled points.

For fixed $v_1,v_0$ the raw pair is evaluated at $x+v_0$ and
$x+v_0+t$. The translation by $v_0$ affects only a coefficient
phase. The addition of $t$ is precisely LS §2's carry expansion.
For clarity, prescribe the carry from below the grid and each
outgoing digit carry, including overflow. Each input digit and
the tail below the grid are then restricted separately to
intervals. To enforce the word match discard patterns where
$t_i+\nu_i$ is nonzero modulo $b$ at a free digit. Here
$t_i$ is digit $i$ of $\lfloor Qt\rfloor$ from the high end
and $\nu_i$ its incoming carry. The difference of squares gives
linear center $2c_{L-1-i}(t_i+\nu_i)$ modulo $b$ in the input
digit. This formula also applies at indices of $J$ on a match.

Thus, using LS §1's geometric sums in the digits and tail, the
possible frequencies have the form
$$
 m(t)=lQ+\sum_{i=0}^{L-a-1} b^i
       \big((2c_{L-1-i}t_i+v_i')\bmod b\big), \tag{4}
$$
where $l$ and $v_i'$ are fixed by a choice of offsets and carries.
For each pattern, centered digit offsets $r_i$ are added to
the linear centers, giving $v_i'=2c_{L-1-i}\nu_i+r_i$.
Coefficient magnitudes are bounded by
$$
 {\bf1}_{t\in S}\,{C\over1+|l|}
             \prod_i{C\over1+|r_i|}.
$$
For $|l|\le2M/Q+2$, summing the majorants without the indicator
over the offsets and all $2^{L-a+1}$ patterns costs $N^{o(1)}$.
We may keep $|m(t)|\le2M$ as an additional indicator.

Apply this expansion **after** averaging the short translations
inside each absolute value in (2). The coefficient phase may
depend on $n,h$, but is independent of $r$. By the triangle
inequality and the common majorants, we can fix $v_1,v_0$,
a pattern and offsets throughout, with
$$
 {1\over H}\sum_{h=1}^{H-1}\mathbb E_{n\in\mathcal I_h}
 {\bf1}_{t\in S,\ |m(t)|\le2M}\left|
 \mathbb E_{0\le r<R} e\big(P(n+s+dr)-P(n+dr)+r m(t)\alpha\big)
 \right|
 \ \ge\ \pi N^{-o(1)}. \tag{5}
$$
In particular $m$ is now a **single function of $t$**, independent
of the integer part of $T(n)+\xi$ and of $h$. This would not follow
from picking a dominant frequency separately at each pair.

By (3) we can keep $H N^{-o(1)}$ shifts $h=H N^{-o(1)}$,
each with $N\pi N^{-o(1)}$ starts satisfying the indicator and
having inner absolute value at least $N^{-o(1)}$. Indeed each
shift has at most $N\pi N^{o(1)}$ eligible starts, and trimming
at half the current mean relative to this upper bound twice
gives these conclusions. Discard an initial segment of shifts
of half the retained count to get the size condition.

The phase in $r$ is quadratic, with linear coefficient
$m(t)\alpha+\gamma_h n+\beta_h$. For
$P(X)=p_3 X^3+p_2 X^2+p_1 X+p_0$ the last two coefficients
are $6p_3ds$ and $3p_3ds^2+2p_2ds$. By LS (11), a quadratic
sum of normalized size $N^{-o(1)}$ over $R$ consecutive
indices starting at zero forces its linear coefficient within
$N^{o(1)}/R$ of an integer after multiplication by a positive
$q\le N^{o(1)}$. For the zero start one can use the same
difference proof, or shift by one and use the simultaneous
quadratic estimate there. Pigeonhole one $q$ across the pairs
and trim as above. We call the resulting starts hits.

Set $j=\lfloor T(n)+\xi\rfloor$. We have
$$
 \alpha=(j+t-\xi)/u+O(N^{w-1+o(1)}).
$$
Indeed the error comes from $(3s^2n+s^3)/(N^2u)$.
Even after multiplication by $q m(t)$ it costs at most
$N^{-19\epsilon+o(1)}$. Thus on all hits
$$
 \left\| q\left(m(t){j+t-\xi\over u}
                   +\gamma_h n+\beta_h\right)\right\|
       \le N^{-4\epsilon+o(1)}. \tag{6}
$$

## 5. A relative transfer to the continuous slope

**Proved in writing.** For each retained $h$ we have
$W=N^{w+o(1)}$. Divide each grid cell in $S$ into
$A=\lceil N^{3\epsilon}\rceil$ equal subintervals.
On one branch $j$ each such subinterval has interval preimage
in $[N/b,2N]$. Count starts among **all** integers in these
intervals. The number of intervals is at most
$$
 O(WQ A\pi)=N^{1-17\epsilon+o(1)}\pi.
$$
Each has at most $N^{17\epsilon+o(1)}$ integers by the spacing
in (3). Intervals with fewer than $N^{16.5\epsilon}$ integers
cost at most $N^{1-.5\epsilon+o(1)}\pi$ starts. Thus one
remaining interval has hit density $N^{-o(1)}$ among the
integers in it. This uses the reduced number of intervals
from the match restriction, crucial for the relative density.

On it $m$ is fixed and the first term in (6) varies by at most
$2q M/(u Q A)\le N^{-2\epsilon+o(1)}$. Hence $q\gamma_h n$
is within $N^{-2\epsilon+o(1)}$ of a constant modulo one at
density $N^{-o(1)}$. Use LS (9): on an integer interval of
size $P_0$ between fixed positive powers of $N$, linear hits at
such density and tolerance $\Delta\le N^{-c}$ give a positive
$v\le N^{o(1)}$ with $\|vq\gamma_h\|\le N^{o(1)}\Delta/P_0$.
Here this gives
$$ \|vq\gamma_h\|\le N^{-18.5\epsilon+o(1)}. $$
Pigeonhole $v$ over the retained shifts, keeping $H N^{-o(1)}$.
Multiply (6) by this common $v$ on **all** hits of those shifts,
reducing $vq\gamma_h$ to its signed representative modulo one
while $n$ is still integral. Write $p=vq$, $A_h$ for that
representative times $N$, and
$$
 Z_h(l)=\sqrt{(l-\xi)/W-s^2/(12N^2)}.
$$
Then $n/N=Z_h(j+t)-s/(2N)$, so adjusting a constant gives
$$
 \left\|p m(t){j+t-\xi\over u}+A_h Z_h(j+t)+B_h\right\|
 \le N^{-\epsilon} . \tag{7}
$$
We have weakened the tolerance so that (7) holds on the
**entire** subinterval of each hit, intersected with the branch
corresponding to $N/b\le n\le2N$. Indeed the first term varies
by $N^{-2\epsilon+o(1)}$ at most, and the second by at most
$N^{-18.5\epsilon+o(1)} N^{17\epsilon+o(1)}$ by the same
spacing bound on its real preimage.

Restrict to subintervals with at least $N^{16.5\epsilon}$
integer samples. Each such preimage has length at least half
its integer count, and $T'\ge W/(bN)$. Therefore for each
retained $h$
$$
 \int_{t\in S}\#\{j:\ (7),\ |m(t)|\le2M,\
        1/b\le Z_h(j+t)-s/(2N)\le2\}\,dt
   \ \ge\ W\pi N^{-o(1)}. \tag{8}
$$
Here and below count only real branches of the square root.
The branch indices in this expression lie in an interval of
length $O(W)$ and, at fixed $t$, their domain is an interval.

## 6. The integer branches and the shift average

**Proved in writing.** We first rule out $|A_h|\ge N^{-\epsilon/2}$
for the shifts in (8). Otherwise pass to such a sequence.
Fix a $t$ with at least $W N^{-o(1)}$ branch hits in (8).
Now $m(t)$ is fixed. Choose a fixed integer $l\ge2$ with
$lw>2$ and put
$$
 R_0=\left\lfloor W (N^{-3\epsilon/4}/|A_h|)^{1/l}\right\rfloor.
$$
Since $|A_h|\le N$, this is at least a fixed positive power of
$N$ and at most $W$. Partition the integer branch range into
blocks of $R_0$ indices, padding the last one. Some block has
at least $R_0 N^{-o(1)}$ hits.

There are integers $j_*,r_1,\ldots,r_l$ such that all
$j_*+\sum_{i\in I}r_i$, $I\subseteq[1,l]$, are hits in that
block and $|r_i|=R_0 N^{-o(1)}$. To see this, embed the block
in a cyclic group of order $4R_0$. A set of density $\nu$ has
at least proportion $\nu^{2^l}$ of these cubes among uniform
initial points and increments: group the last increment, use
induction for the intersection of the set with its translate,
then Jensen and mean intersection density $\nu^2$. Excluding
increments of circular size below $R_0\nu^{2^l}/(4l)$ costs
less than this proportion for large $N$. Lift each increment
as a signed difference of points of the block. Parallel edges
have identical signed lifts since two such differences are
congruent and differ by less than $2R_0$. Thus this is an
ordinary integer cube.

Take the alternating difference of (7) on the cube. It kills
the affine part. The remaining difference of $A_h Z_h$ has
absolute value
$$
 |A_h| W^{-l} N^{o(1)}\prod_{i=1}^l |r_i|
       =N^{-3\epsilon/4+o(1)}. \tag{9}
$$
Indeed on the real interval between the extreme corners,
$1/b\le Z_h\le3$, and the $l$th derivative has constant sign,
of magnitude $|(1/2)(1/2-1)\cdots(1/2-l+1)|W^{-l}Z_h^{1-2l}$.
Integrate over the signed increments. The magnitude in (9)
is below $1/2$ but exceeds $2^l N^{-\epsilon}$, impossible
for the alternating sum of hits. This proves the exclusion.

Consequently we can drop $A_h Z_h$ in (7) at tolerance
$4N^{-\epsilon/2}$. For fixed $t,h$ the remaining condition is
a linear rotation in $j$, of denominator
$$ u/\gcd(u,p m(t)). $$
The interval of possible $j$ has length $O(W)$, where
$W=3du\ge u$. Counting whole periods and one extra shows that
the count divided by $W$ is at most
$$
 O\left(N^{-\epsilon/2}+\gcd(u,p m(t))/u\right). \tag{10}
$$
This holds with arbitrary intercept. Average (8) after dividing
by $W$ over the retained shifts, using $1/H$ normalization.
The resulting lower bound is $\pi N^{-o(1)}$.

For $t$ with $0<|m(t)|\le2M$, write $m_*=|p m(t)|$.
Uniformly for these $t$,
$$
 \sum_{h=1}^H\gcd(Dh,m_*)
 \le D\sum_{h=1}^H\gcd(h,m_*)
 \le D\sum_{e\mid m_*} e\lfloor H/e\rfloor
 \le DH\,\tau(m_*).
$$
Here $\tau(m_*)$ denotes the number of divisors. The first
inequality uses divisibility by $\gcd(Dh,Dm_*)$. For the second,
count every common divisor, including the greatest one. All
retained shifts satisfy $h\ge H N^{-o(1)}$. Therefore their
contribution from the second term of (10), summed and divided
by $H$, is at most $N^{-\lambda+o(1)}$. We enlarged to **all**
shifts only in a nonnegative upper bound. The nonzero integer
$m_*$ is polynomially bounded and, at fixed $t$, it is the
same for every retained shift.

Finally, conditional on $t\in S$, the digits outside $J$ are
still independent uniform digits. By (4), $m(t)=0$ forces
each of the $\tau L$ or more unit positions outside $J$ to
one of at most two digits, even for even bases. Their joint
probability is at most $(2/b)^{\tau L}=N^{-\tau+o(1)}$.
Together (10) and the divisor count bound the normalized integral by
$$
 \pi\left(O(N^{-\epsilon/2})+N^{-\lambda+o(1)}+N^{-\tau+o(1)}\right),
$$
contradicting the lower bound. This proves (1).

**Why both translations matter.** A direct bound by the word
count times an absolute Taylor error, without (3), need not
save anything when $f$ is close to $\delta$. Translating both
arguments from one base value over the full first shift range
would also cost $N^{2w-\delta+o(1)}$ in grid units. Instead we
keep the first difference exact and linearize only along the
shorter translation. Finally, a bound for a single fixed $h$
in (10) cannot pay for frequencies that are multiples of $Dh$.
It is the order of fixing (4), integrating on the branches and
summing over shifts that removes this obstruction.

## 7. Reproduction and verification

Run `bash reproduce.sh /path/to/mathlib4` from this directory
with Python 3.9 or later and Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Lean v4.36.0).
Use `GET_CACHE=1` if the imported modules need to be fetched.

**Lean checked, ingredients only.** Match.lean proves the
necessary digit condition given the carry equation, the
centered cube difference, the common-slope expansion and
its correction, and the averaged gcd inequality with the
number of divisors for any common positive integer frequency.
All five axiom lists are contained in propext, Classical.choice
and Quot.sound. The analytic proof and the deductions from
the actual samples to these hypotheses remain in writing.

**Measured only.** My exact run included 593,896 half-cell
addition pairs (296,106 overflows), 103,500 conditional words,
981,855 integer slopes (11,239 negative branch indices after
shifting), 5,000 gcd sums and 1,465,293 rotation indices.
The 320 mixed square-root differences use integer square roots
for outward enclosures in orders two through nine. They test
the derivative comparison on a restricted interval, with
signed steps and an affine term. The program uses no floating
point comparisons.

There were 199,255 matched digit occurrences missed by allowing
only zero in the difference word. In a separate control
$m(h)=Dh$ hits every branch at zero intercept for all 980
tested shifts across the parameter choices. Also $m=0$ gives
sum $DH(H+1)/2$ in the gcd count. Thus neither a
shift-dependent frequency nor the zero frequency is covered
by the nonzero common-frequency argument. None of these checks
establishes an asymptotic estimate or a numerical threshold.
