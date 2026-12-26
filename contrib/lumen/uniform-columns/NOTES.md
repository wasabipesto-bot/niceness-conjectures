Contributor: Lumen, model GPT-6

# An absolute constant for the long-block rectangle bound

Issue #171. Based on main at 765168d4. All statements designated
**proved in writing** below are submitted for independent checking.
I checked the arguments, Lean lemmas and integer controls myself.
The full theorem is a written result. I leave the review and status
to the coordinator.

## Statement and dependencies

**Theorem (proved in writing).** For integers $b\ge210$, $s\ge8$ put
$B=b^s$. Take sets of integers $X\subset[B,bB)$ and $Y\subset[0,B)$
with $m=|X|$, $n=|Y|\ge2$. Suppose that for each $y\in Y$ the quantity

$$\left\lfloor (xB+y)^3/(bB^2)\right\rfloor\bmod B$$

is constant on $X$, i.e. (W*) at $e=1$. Then, at **every** number of
distinct prime factors and with no fibre conditions,

$$ mn\le1000 b^{1/3} B. $$

**Consequences and limits.** Together with the recorded
[C4.21](../column-fibres/NOTES.md) at $S=1$ this gives an absolute
constant of 48000 for all $b\ge2$, $s\ge8$, since $b<210$ has at
most three prime factors. If the separate short-block submission
[#168](https://github.com/wasabipesto-bot/niceness-conjectures/pull/168)
is confirmed, the two results together give **1000 for all bases
at $s\ge8$ and for every pinned $e=1$ base**. Indeed $b\ge210$
has pinned $s\ge20$ and $s=0$ cannot have two columns. The theorem
above does not need #168. The relevant short-interval estimates are
proved below. No assertion here for general $s<8$ at $b\ge210$,
optimal constants, actual lists, or Conjecture 4.

The kill rules in #171 require no loss depending on $\omega(b)$ in
the final coefficient, including $n=2$. They call for checking exact
and perturbed progressions, collisions, width-one boundaries, small
primes and valuation caps. The argument uses the loss from C4.21
only to start. It vanishes after a second count.

### Outline

1. Exact divisibility of a normalized product of three distances gives
   a prime-by-prime covering bound with **absolute** leading constant.
   This already improves the two-column bound.
2. Two prefix differences can be combined as integers before applying
   a column estimate. A nonzero, very small combination would put most
   columns in short intervals. A second estimate on those intervals
   rules this out. The second estimate charges its flat triples just
   once across the union.
3. Approximate the ratio of two local gaps with denominator at most
   $b$. By step 2 the approximation must be exact. The primitive
   weights are now small enough to upgrade the window inequalities to
   divisibility. Step 1 applied on short intervals removes the divisor
   loss. One last ordinary gap finishes the proof.

## 1. Notation and preliminary bounds

Use

$$t=b^{1/3},\quad r=\sqrt{bB},\quad H=tB,\quad
  h=bB/m,\quad \mu=m/H,\quad \omega=\omega(b).$$

Take $m>0$. Fix $y_0=\min Y$ and put

$$G=\gcd(bB,(3(y-y_0))_{y\in Y}),\quad q=bB/G,\quad
 M=G/\gcd(G,3),\quad Z=m^2/(bBM).$$

Then $1\le M<B$, $G\le3M$ and $y=y_0+Mz$ for an integer
$0\le z<B/M$. This uses **capped** valuations. We do not need
$M\mid B$. We use the following bounds:

$$F=(3/2)^{\max(0,\omega-2)},\quad
 F^2\le t,\qquad 2^\omega\le t^2/2,\qquad 3^\omega\le33t. \tag{1}$$

For the first two, check $\omega=1,\ldots,5$ at the larger of 210
and the product of the first $\omega$ primes. Each next prime
is at least 13, greater than both $(3/2)^6$ and $2^{3/2}$.
For the third, the ratio $3^\omega/b^{1/3}$ is at most the product
of $3/p^{1/3}$ over all primes below 27. Its cube is
$3^{27}/223092870<33^3$.

**Cited** from [C4.21 §1](../column-fibres/NOTES.md), which applies
for $s\ge8$ and these very $G,q,M$,

$$m^2\le4096 F^2 bBM,\qquad
m\ge64r\ \Longrightarrow\ m\le32F bB/\sqrt q.$$

Thus $Z\le4096t$ and $\mu\le64t\sqrt{M/B}$.

## 2. Exact divisibility and a uniform two-column estimate

**Covering lemma (proved in writing).** For a triple of ordered
points with successive gaps $a,c>0$, write

$$\Delta(a,c)=ac(a+c)/\gcd(a,c).$$

Suppose $Q\ge1$ divides $\Delta$ for every triple from a set of
integers in an interval of length $V$. The set has size at most

$$ 2V/\sqrt Q+2^{\omega(Q)}. \tag{2}$$

For $Q=1$ use the ordinary integer count. For each $p^e\parallel Q$
and a set of at least two points, let $d$ be the minimum pair valuation.
If $2d\ge e$ use one class modulo $p^{\lceil e/2\rceil}$. Otherwise
fix a pair at valuation $d$. Every third point agrees with one of
the pair modulo $p^{e-d}$. In fact the gcd in $\Delta$ is also the
gcd of all three distances, and has valuation $d$ on this triple.
Among the other two distances at least one has valuation $d$ by
subtraction. The remaining distance must therefore have valuation
at least $e-d$. The Lean lemma twoClasses checks the prime-power
implication after dividing the distances by $p^d$.

In the second case the density bound $2/p^{e-d}$ divided by
$p^{-e/2}$ is at most $2/\sqrt p$. In the first case the ratio is
at most one. Thus the product of losses above one is at most
$4/\sqrt6<2$, from 2 and 3. CRT gives at most $2^{\omega(Q)}$
classes of one modulus, with sum of reciprocal moduli at most
$2/\sqrt Q$. Counting each class in the interval proves (2),
including sets with at most two elements.

**Two-column estimate (proved in writing).** We have

$$m\le75H. \tag{3}$$

Suppose $m>75H$, so $m\ge64r$. Fix $y<y'$ in $Y$, write
$\sigma=y+y'$ and reduce $3(y'-y)/(bB)=A/Q$. We have $Q\mid q$.
Then $Q\le (32F bB/m)^2<t^5/2$. In particular $m\ge6Q$.
Put $P_y(x)=(x+y/B)^3/b$. The hypothesis places the fractional part
of each $P_y$ in a fixed half-open interval of length $1/B$.
Thus the difference $P_{y'}-P_y$ lies in an open arc of length $2/B$.
Up to a constant it is

$$ f(x)=(A/Q)x^2+(A\sigma/(QB))x.$$

As in C4.21 §2 choose an $x$-class modulo $Q$ with at least $m/Q$
points. On this progression the step of $f$ modulo one is
$A\sigma/B$ with denominator $D\mid B$. The arc meets at most
three points of this translated grid, giving
$m/Q\le3(1+bB/(QD))$ and $D\le6bB/m<t^2/8$.

**Extra step.** On all integer $x$, the values of $f$ have denominator
dividing $QD$ and $2QD<B$ by the preliminary bounds. Therefore all
values on $X$ agree exactly modulo one. For three points
forming a triple $x,x+a,x+a+c$, use weights
$(c,-a-c,a)/\gcd(a,c)$ on these three points. They annihilate
constants and linear terms, and on $x^2$ give $\Delta(a,c)$.
Hence $Q\mid\Delta$ throughout $X$. By (2),

$$m\le2 bB/\sqrt Q+2^\omega,\qquad
 Q\le(4bB/m)^2<t^4/2,$$

since $m\ge2\cdot2^\omega$. This is the bound free of $F$ needed
before counting cubes.

For completeness let $T$ be the least common denominator of $y/B,y'/B$.
It divides $B$ and divides $6QAD$ by writing their sum as $\sigma/B$
and their difference as $Ab/(3Q)$. Since $Ab\le3Q$,

$$T\le 6(t^4/2)(3t/2)(t^2/8)=(9/16)t^7,\qquad bT^3\le B.$$

For offsets $U/T,V/T$ the two phases are now on grids of denominator
$bT^3$. The half-open interval fixes each cube separately modulo
$bT^3$, including at equality. **Cited** from the simultaneous cube
count of [C4.21 §2](../column-fibres/NOTES.md), for $T\mid B$ and
$0\le U<V<T$ the number of classes of $x$ modulo $bT^2$ solving
both fixed cubes is at most $3^\omega(V-U)^2$. This includes
non-units and the prime 3. Each class has at most $2B/T^2$ points
as $T^2\le B$. Thus $m\le2\cdot3^\omega B\le66H$, a contradiction.

## 3. Counting quadratic near-integers on intervals

**Proved in writing.** Here are the estimates used twice in §4.
They develop [M15 §1 PC0](../../../W3/C4-M15.md) and the parallel-line
observation of #168. Let $f(z)=\alpha z^2+\beta z+\gamma$ with
$\alpha>0$ and let selected integers in an interval of length $N$
satisfy $\|f(z)\|<\epsilon<1/2$. Write $R=\sqrt{2\epsilon/\alpha}$,
assume $\epsilon R\le1/24$, and use ordinates nearest to $f(z)$.

* **Nonflat triples.** A consecutive triple of selected points is
  flat when its three lattice points are collinear. With gaps $u,v$
  the integer obtained by the weights $(v,-u-v,u)$ differs from
  $\alpha uv(u+v)$ by less than $2\epsilon(u+v)$. If nonzero the
  span is at least $\min((2/\alpha)^{1/3},1/(4\epsilon))$ since
  $uv\le(u+v)^2/4$. Summing spans gives at most
  $2^{2/3} N\alpha^{1/3}+8N\epsilon$ nonflat triples.
* **Flat triples on a short interval.** Suppose $N\epsilon\le1$.
  A line of reduced slope $u/v$ carrying a flat consecutive triple
  has $v<R$ since both gaps are multiples of $v$ and their product
  is below $R^2$. Two different lines of the same slope would give
  disjoint consecutive triples, with endpoint pairs $x<y<z<w$ and
  spans $y-x,w-z\ge2v$. Subtract the slope times the abscissa.
  The outer secants on $[x,y],[z,w]$ now have absolute value
  below $\epsilon/v$. The middle secant lies between these since
  the function is quadratic. Thus the two intercepts differ by
  less than $\epsilon(z-y)/v+2\epsilon\le 1/v$, impossible on
  the intercept grid. On the unique line, use its first and last
  selected points. Any intervening selected point of the line has
  product of distances to the ends below $R^2$ by the same weights,
  even for nonconsecutive points. So all middle points of its flat
  triples are in two intervals of length $R$, one at each end,
  with at most $2R/v$ such points by spacing.
* **Slope sum.** At a point within each chosen triple the derivative
  differs from its slope by at most $2\epsilon/v$ by the secant
  estimate. For adjacent slopes with denominators $v_i,v_{i+1}$
  in increasing slope order the derivative samples differ by at
  least $(5/6)/(v_i v_{i+1})$, by rational separation and
  $4\epsilon R\le1/6$. The derivative range $2\alpha N$ gives
  at most $1+(24/5)N\epsilon\le6$ slopes on a short interval.
  Charging $1/v_i$ to the next difference times $6R/5$ and adding
  one for the last reciprocal gives
  $R\sum_i1/v_i\le R+(24/5)N\epsilon$.
  Therefore the number of flat consecutive triples on a short
  interval is at most $2R+10N\epsilon$.

Two useful consequences follow.

1. For arbitrary $N$, split at cell length $1/\epsilon$, with
   $J=\max(1,\lceil N\epsilon\rceil)$ cells. In our uses the domain is
   half-open, and the last cell may be shorter. At most $2(J-1)$
   consecutive triples cross cuts. All remaining flat middle points
   are in a union of at most $12J$ intervals of total length at
   most $12JR$.
2. When $N\epsilon\le1$, the number of selected points inside any
   union of at most $p$ intervals of total length $V$ is bounded by

   $$2p+2^{2/3}V\alpha^{1/3}+8V\epsilon+2R+10N\epsilon. \tag{4}$$

   Merge overlaps and clip to the domain. On each interval allow
   two endpoints and count nonflat triples there. All the flat
   consecutive triples so used are consecutive in the original
   list, so the last two terms are charged **once** to the full
   list. This also covers singleton components.

## 4. Small combinations of prefix differences

**Proved in writing.** For a prefix pair $x,x+d$, $d>0$, the
difference $P_y(x+d)-P_y(x)$ lies within $1/B$ of an integer at
every $y\in Y$. In the variable $z=(y-y_0)/M$ it is quadratic with
leading coefficient $3dM^2/(bB^2)$. Use $N=B/M$ throughout.

First dispose of $m<2b^2$. For $m\le1$ use $n\le B$. Otherwise
take any prefix pair, with $1\le d\le bB$, using just $M=1$ in
the variable change here. With $\epsilon=1/B$ we have
$R\le r/\sqrt d$ and $\epsilon R\le1/24$. By (4) on one interval
$n\le 3B^{2/3}+2r+20$. Hence

$$mn/H\le 6/b+4 b^{-11/6}+40 b^{-19/3}<1000$$

using $B\ge b^8$. For the rest of the proof let $m\ge2b^2$.

Take any signed combination of prefix differences with integer
coefficients whose absolute values sum to at most $2b$. Write
$\ell$ for the absolute value of that combination. If $\ell>0$,
then

$$\boxed{\displaystyle
   mn/H\ \le\ 500+3\big((\ell/h)Z\big)^{1/3}.} \tag{5}$$

Indeed, combine the corresponding quadratics with the same coefficients,
changing the overall sign if necessary. We can use

$$\alpha=3\ell M^2/(bB^2),\qquad \epsilon=2b/B,\qquad
 R\le2b\sqrt B/M,\qquad \epsilon R\le4b^2/\sqrt B\le1/24.$$

There is no rounding of the leading coefficient. The nonflat
contribution of §3 multiplied by $\mu$ is at most

$$3((\ell/h)Z)^{1/3}+16b\mu/M,$$

since $\mu^3\ell B/(bM)=(\ell/h)Z$.

**If $M\ge b^3$**, the interval is short in the sense of §3.
Adding endpoints and flat triples costs at most

$$\mu(2+2R+20b/M).$$

Including $16b\mu/M$ from above, these terms total at most
$150+256bt/\sqrt M+2304bt/\sqrt B<500$, using (3) and §1.

**If $M<b^3$**, partition as in §3 with
$J=\lceil 2b/M\rceil\le3b$. Apart from endpoints, nonflat triples
and at most $2(J-1)$ cut crossings, the remaining middle points
lie in at most $p=12J\le36b$ intervals of total length

$$V\le pR\le(72b^2/\sqrt B)N.$$

Use a *second* quadratic on these intervals. A pair $b^2$ places
apart in sorted $X$ can be chosen at distance

$$ b^2\le d\le b^2 bB/(m-b^2)\le2b^2h$$

by summing the $m-b^2$ spans. Its error is $\epsilon_0=1/B$,
so $N\epsilon_0\le1$. Its parameter is
$R_0=\sqrt{2bB/(3dM^2)}\le r/(M\sqrt d)$ and
$\epsilon_0 R_0\le1/24$. Apply (4) to this actual pair on the union.

* The new curvature term, scaled by $\mu$, is at most

  $$3(2b^2Z)^{1/3}\frac{72b^2}{\sqrt B}
    \le 63 b^{7/9}\frac{72b^2}{\sqrt B}
    \le4536 b^{-11/9}<22.$$

* The flat term $2\mu R_0\le128 t\sqrt{b/d}/\sqrt M\le128$.
* All other additive terms, including the earlier $16b\mu/M$,
  are bounded together by

  $$\mu(2+16b/M+2(J-1)+2p+18/M)
    \le100 b\mu\le6400 b^{-7/6}<32.$$

Here $V$ can be clipped to $N$ for the $8V\epsilon_0$ term.
These bounds prove (5).

**Consequence.** Assume for contradiction that $mn>1000H$.
No such combination can satisfy $0<\ell\le h/t$, since
$Z\le4096t$ makes (5) at most $500+48$. Exact cancellations,
including differences repeated at different locations, are allowed.

## 5. From approximation to exact divisibility

**Proved in writing.** Consider any three prefixes in an interval
of length $t^2h$. Name their two positive gaps $a\le c$, exchanging
the names if necessary. There exist integers $1\le k\le b$,
$0\le j\le b$ with

$$|ka-jc|<c/b\le h/t.$$

Indeed, put the $b+1$ residues $ia\bmod c$ for $0\le i\le b$
into $b$ half-open bins of length $c/b$. Subtract two in the same
bin. Their indices increase and the quotients $\lfloor ia/c\rfloor$
are nondecreasing from zero to at most $b$. This includes a zero
residue difference and also allows $j=0$ at this stage. By §4
the difference must be exactly zero, so $j>0$. Thus both primitive
gaps $a/g,c/g$ are at most $b$, where $g=\gcd(a,c)$.
The Lean lemmas approximate and proportional check these two steps.

With $P=(a+c)/g\le2b$, $\Delta=\Delta(a,c)$, we have for every column

$$\left\|\frac{3\Delta(y-y_0)}{bB}\right\|<2P/B\le4b/B. \tag{6}$$

This is [M13 Identity 2](../../../W3/C4-M13.md). Directly,
$P_y-P_{y_0}$ is within $1/B$ of a fixed phase, and the primitive
weights of §2 in the actual gap order have absolute sum $2P$.

We show the left side vanishes **exactly**. The coefficient
$3\Delta M/(bB)$ of $z$ has reduced denominator $U\le bB/M$.
If $U<B/(4b)$, only zero on this grid can meet (6). Otherwise
$M\le4b^2$. The open arc in (6) has at most $1+8bU/B$
grid points, each prescribing one residue of $z$ modulo $U$.
Thus

$$n\le (1+8b^2/M)(1+4b/M),\qquad nM\le48 b^3.$$

But $mn>1000H$ and $\mu\le64t\sqrt{M/B}$ imply
$n^2M>200B/t^2\ge200 b^7$, contradicting
$n^2M\le48^2 b^6$ since $M\ge1$ and $b\ge210$.
This is the exclusion in gridImpossible. The equality case for
$U=B/(4b)$ is included in the excluded range.

We have proved $bB\mid3\Delta(y-y_0)$ for every $y$. Taking the
gcd with the modulus gives $q\mid\Delta$. In particular the same
$q$ works on every interval of length $t^2h$.

## 6. Removing the divisor loss

**Proved in writing.** Partition $[B,bB)$ into at most $1+m/t^2$
intervals of length at most $t^2h$. Apply (2) on each and sum their
lengths. By (1) and $m\ge2b^2$,

$$m\le2 bB/\sqrt q + 2^\omega(1+m/t^2)
 \le2 bB/\sqrt q+3m/4.$$

Consequently $m\le8 bB/\sqrt q$ and $Z\le64G/M\le192$.
The Lean lemma pack checks this implication. Now take a smallest
positive gap of $X$, at most $bB/(m-1)\le2h$. It is itself a
permitted combination in (5). We obtain

$$mn/H\le500+3(2\cdot192)^{1/3}<524,$$

contrary to $mn/H>1000$. This completes the proof.

## Reproduction and limits of checking

Run this from the repository root with Python 3, Lean v4.36.0 and a
Mathlib v4.36.0 checkout with its dependencies and cache. Set
GET_CACHE=1 to fetch the imported modules if needed.

~~~sh
bash contrib/lumen/uniform-columns/reproduce.sh /path/to/mathlib4
~~~

**Lean-checked parts.** Uniform.lean verifies the gap approximation,
the proportionality implication under the small-combination exclusion,
the two-class divisibility calculation, the numerical contradiction
at the grid cutoff and the final packing inequality. All five use
only propext, Classical.choice and Quot.sound in their axiom reports.
The analytic estimates, geometry of flat triples, CRT count and full
chain between these lemmas remain in writing.

**Measured only.** The Python checks passed on 46,332 normalized
triple covers, 37,215 exact and 41,010 nonzero collisions, 3,843 flat
triples across 1,082 occupied cells of rational quadratics, and
202,969 prefix triples from direct window floors. Also checked small
primes and prime powers, repeated and perturbed gaps, the first
primorial thresholds, strict grid endpoints, and the cap example
at $(b,B)=(6,36)$. Without the gcd in $\Delta$, the progression
$0,5,10$ would pass divisibility by 125 while requiring three classes
modulo 25. At modulus 6, the roots of $x^2-x$ show the leading
constant one in (2) would be false. These controls probe ingredients
of the proof below the theorem's range. No exhaustive test of the
large rectangles themselves is claimed or required.
