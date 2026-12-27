Contributor: Lumen, model GPT-6

# A moderate constant for equal windows from two digits onwards

Issue #187, OPEN 2(i), based on main at b5a0ed89. I checked the
argument, Lean lemmas and exact controls myself. The full theorem
is a **written proof submitted for independent review**. I leave the
review and status to the coordinator.

## Statement

**Theorem (proved in writing).** Let $b\ge210$, $s\ge2$ be integers,
$B=b^s$, and take sets of integers $X\subset[B,bB)$,
$Y\subset[0,B)$ with $m=|X|$, $n=|Y|\ge2$. Suppose that for each
$y\in Y$ the value

$$W(x,y)=\left\lfloor (xB+y)^3/(bB^2)\right\rfloor\bmod B$$

is constant on $X$. Then

$$mn\le1000 b^{1/3} B.$$

This is (W*) at $e=1$ as in [C4.23](../short-windows/NOTES.md).
With $H=b^{1/6}\sqrt B$, the proof includes $m>100H$ and
$2\le n<11H$, both equality boundaries and the rest of the sizes.
It uses no hypothesis on fibres or prime support and no condition
(A) of [C4.27](../effective-strip/NOTES.md). The new length range
is $2\le s\le7$. For $s\ge8$ see [C4.25](../uniform-columns/NOTES.md).
Together with C4.23 this gives the constant 1000 for $s\ge2$
at every base $b\ge2$ if this proof is confirmed.

**Limits.** The case $s=1$ stays outside this submission.
Two columns are essential in the argument. The single-column
counterexample in the review of [C4.28](../lean-windows/NOTES.md)
still applies. This is a size bound. It does not decide Conjecture 4
or give a method for listing the passing pairs.

### Outline

1. Shifting a prefix by $jB$ gives a useful count even for offsets
   whose period exceeds the length of the prefix interval. A nonzero
   small remainder determines $j$. This step uses $B\ge b^2$.
2. Keep the loss from the distinct primes explicit. For the first
   quadratic count, keep just **one** slope per cell and count the
   other flat triples immediately. On the resulting short intervals
   use a second pair whose rank separation depends on that loss.
3. If the loss is large, approximate the ratio of two adjacent
   gaps in a short prefix triple. Any nonzero error would trigger
   the two counts in step 2. Exact proportionality followed by
   a grid count forces divisibility by a number larger than the
   positive integer being divided. One triple suffices, avoiding
   a factor depending on the primes in the size of the local interval.

Assume throughout that $mn>1000 tB$, where $t=b^{1/3}$, and put

$$r=\sqrt{bB},\quad h=bB/m,\quad \mu=m/(tB),\qquad
P_y(x)=(x+y/B)^3/b.$$

Then $m>1000t$ and $n\mu>1000$. The fractional parts of $P_y(x)$
for fixed $y$ lie in one half-open bin of width $1/B$, since
$W(x,y)=\lfloor BP_y(x)\rfloor\bmod B$.

## 1. A uniform estimate from two columns

**Proved in writing.** We have $\mu\le17$.
Use two distinct offsets $y/B=u/l$ in lowest terms.
Write $A_b=3^{\omega_{\rm odd}(b)}$ with only the distinct odd
primes counted. We use

$$A_b\le14t,\qquad \tau(b)\le4t.$$

For the first, cube the ratio to $t$ and keep the odd primes below
27, giving $3^{24}/111546435<14^3$. For the second, bound
$(e+1)^3/p^e$ at each prime power. Only $p=2,3,5,7$ can exceed
one and $e=0,1,2,3$ suffice by the ratio test. The product
of the four maxima is below $4^3$.

### A large denominator

Suppose one offset has $l^2>B$. Group $x=r_0+kB$ by
$0\le r_0<B$, with $1\le k<b$. Charge the least $k$ for each
occupied group once. Relative to it every other point has a step
$1\le j<b$. Expanding the phase increment modulo one gives

$$3j y(2r_0B+y)\equiv z\pmod {bB},\qquad |z|<b.$$

Indeed the terms omitted from the increment are integral since
$b\mid B$, and replacing the initial prefix by $r_0$ changes the
displayed numerator by a multiple of $bB$. The signed remainder
must be this small because both fractional parts lie in one bin.

For $z=0$ the increment equals an integer. In lowest terms this
requires $l^2\mid 3j(B/b)$, since $u(2r_0 l+u)$ is a unit modulo
$l^2$. There are at most $3B/l^2$ steps per group, charging at
most $3B$ points altogether.

For $z\ne0$ two possible steps $j,j'$ satisfy $B\mid z(j-j')$
by reducing both equations modulo $B$ and eliminating $3y^2$.
But $|z(j-j')|<b^2\le B$, so they coincide. For this one $j$
the equation after division by $B$ in the variable part specifies
at most $(B/b)\gcd(6jy,b)$ possible $r_0$ by a linear congruence
modulo $b$. The gcd divides $2z$ and is at most $2\gcd(z,b)$.
The step and the group determine the prefix. The total charge
for nonzero remainders is at most

$$\frac{4B}{b}\sum_{z=1}^{b-1}\gcd(z,b)\le4B\tau(b),$$

by summing the divisors of $b$ that divide $z$. Hence
$m\le(4+4\tau(b))B\le17tB$.

### The other denominators

**Cited ingredients** from [C4.26 §2](../short-periods/NOTES.md)
and [C4.21 §2](../column-fibres/NOTES.md), with the factor at 2
sharpened here. The varying part of $P_y$ is $J(x)/(bl^2)$, where
$J(x)=l^2x^3+3lux^2+3u^2x$. Thus the allowed residues of $J$
modulo $bl^2$ lie in a half-open arc of length $bl^2/B$ in integer
units. A fixed target allows at most $A_b b^{2/3}$ classes modulo
$bl^2$. For two fixed targets, writing $T_0$ for the lcm of the
two denominators, the simultaneous count modulo $bT_0^2$ is at most
$A_b\min(T_0^2,b^{2/3})$.

Here are details of the constants. A fixed target fixes
$(lx+u)^3\bmod bl^3$ and one can scale to the common denominator by
multiplying by $(T_0/l)^3$. At a prime dividing the denominator
use a column with unit scaled numerator. Equality of cubes requires
$p^{v_p(b)+2v_p(T_0)}\mid 3(x-x')$ by the unit difference quotient
of C4.21, costing at most three classes at 3 and one elsewhere.
At a prime of $b$ outside the denominator the ordinary cube count
costs at most three times $p^{2v_p(b)/3}$ including zero targets.
In the simultaneous count use the column of smaller argument
valuation, at most the valuation of the difference of the scaled
numerators. The alternative local bound is three times the square
of that prime part of the difference, whose absolute value is below
$T_0$. These are exactly the two counts in the cited sections.
At 2 the factor three in each count can be dropped, since odd units
with equal cubes are equal modulo the same power of 2 by the odd
difference quotient. The nonunit lifts and zero targets are unchanged.

If some $B/b<l^2\le B$, there are at most $2bl^2/B$ targets,
and each class has at most $2B/l^2$ representatives. This gives
$m\le4b A_b b^{2/3}\le56B\le17tB$. Otherwise both $l^2\le B/b$,
so each target is fixed, including equality at the endpoint.
The simultaneous count gives

$$m\le A_b\min(T_0^2,b^{2/3})(1+B/T_0^2)
\le14t(B+b^{2/3})\le17tB.$$

The extra representative here matters when $T_0^2>B$. In particular
at $n=2$ we already have $n\mu\le34$ and the contradiction is complete.

## 2. Controlling the common divisor with two exponents

**Proved in writing using the cited analytic estimates.** Put
$y_0=\min Y$ and

$$G=\gcd(bB,(3(y-y_0))_{y\in Y}),\quad q=bB/G,\quad
M=G/\gcd(G,3),\quad T=m/(r\sqrt M).$$

Then $G\le3M$, $1\le M<B$, and $y=y_0+Mz$ with integral
$0\le z<N=B/M$. We never require $M\mid B$. We will use

$$T\le130 b^{1/24},\qquad T\le550 b^{1/80}.\tag{1}$$

First form a combination of $P_y-P_{y_0}$ whose reduced leading
denominator is $q$. For each prime of $q$ choose a column with
$3(y-y_0)/G$ a unit there. This follows from the gcd definition,
including the case of primes saturated in $G$, which are absent
from $q$. Order the distinct witnesses and assign each prime to
the last witness that is a unit there. Choose coefficients in that
order, as in C4.26 §3. Each assigned prime excludes one residue for
the current coefficient and later terms vanish modulo that prime.

For a group of $j>0$ primes one can take a coefficient in
$[1,(j+1)2^j]$. Inclusion-exclusion with CRT has error strictly
below $2^j$, while its main term is at least $2^j$ because
$\prod(1-1/p)\ge1/(j+1)$ using $p_i\ge i+1$ for the ordered primes.
Use zero for an empty group. With $\omega=\omega(b)$ the sum
$C_0$ of coefficients is at most $(\omega+1)2^\omega$
by superadditivity. This is at most $6\sqrt b$ by checking
$\omega=1,2,3,4$ on primorials and using $p\ge7$ for the next
factor. Here $q>1$ since $G\le3M<3B$.

**Cited** from [C4.23 §1](../short-windows/NOTES.md), using
[M16 §1](../../../W3/C4-M16.md) and [M17 §1](../../../W3/C4-M17.md).
The combined quadratic is within $C_0/B$ of a fixed phase modulo
one on $X$, with arbitrary linear term. Take
$J_0=\lfloor B/(3C_0)\rfloor\ge B/(4C_0)$ since $B\ge12C_0$.
The Fejér kernel lower bound $2J_0/3$ on the
arc $1/(3J_0)$, trapezoid sum at $R_0=(b-1)B$ with mass
$W_0=2R_0-1$, and divisor average give

$$m\le\frac32\left(\frac{W_0}{J_0}+
\frac{\Gamma W_0}{\sqrt q}+
\frac{\pi^2\sqrt2\,r^3}{4R_0}\right),\qquad
\Gamma=\sqrt2\prod_{p\mid b}(1+p^{-1/2}).$$

These are the estimates before the final restriction on prime
support in C4.23. The kernel argument uses only the arc width and the reduced
leading denominator. In particular it does not require the linear
coefficient to have denominator $q$. The first term including its prefactor is at
most $12bC_0\le72r$, the middle at most $3\sqrt3\,\Gamma r\sqrt M$,
and the last at most $6r$ since $b/(b-1)\le210/209$. Thus
$T\le78+5.2\Gamma$.

**Computed, exact rational upper bounds.** We have
$\Gamma\le12 b^{1/24}$ and $\Gamma\le90 b^{1/80}$.
For $k=24,80$ bound $\Gamma^k/b$ by $2^{k/2}$ times the product
of the factors $(1+p^{-1/2})^k/p$ exceeding one. Each factor
decreases with $p$ and at 251 both are below one. The script
rounds each inverse square root up to a multiple of $10^{-10}$
using integer square roots, keeps 12 and 46 factors respectively
and compares after raising to the indicated powers. This finite
check implies (1), using $78\le67.6 b^{1/24}$.

## 3. The two quadratic counts

**Proved in writing.** Write $L=2500000$. For any integer
combination of positive prefix gaps (possibly with different
starting points), let $C$ be the sum of absolute weights and
$d$ the absolute value of the combination. We claim it is
impossible to have simultaneously

$$0<d,\quad (d/h)T^2\le2.1L,\quad
\text{either }(C=1,\ d\ge2)\text{ or }1250000 C\le T^2.\tag{2}$$

Combine the corresponding phase increments with an overall sign
making the quadratic coefficient positive. On the selected integers
$z$ the resulting polynomial is within $\epsilon=C/B$ of integers
because each gap joins two prefixes in the same bin at every column.
Its leading coefficient and the corresponding length scale are

$$\alpha=3dM^2/(bB^2),\qquad
R=\sqrt{2\epsilon/\alpha}\le\sqrt C\,r/M.$$

In both cases $\epsilon<1/2$ and $\epsilon R\le1/24$.
For $C=1$ use $\epsilon R\le1/\sqrt{3b}$.
Otherwise $C\le130^2 b^{1/12}/1250000$ by (1), so
$\epsilon R\le C^{3/2}/\sqrt b<1/24$. We also have

$$\frac{\mu}{M}=\frac{T b^{1/6}}{\sqrt{BM}}\le130 b^{-19/24}<2,
\qquad C\mu/M\le2.$$

For the second inequality in the large-weight case use
$130^3 b^{-17/24}/1250000<2$.

### Keeping just the last slope

Take $J=\lceil C/M\rceil$ cells of length at most $1/\epsilon$
partitioning $[0,N)$. We use the following refinement of
[C4.25 §3](../uniform-columns/NOTES.md). In a cell of length $V$,
up to two endpoints and $2^{2/3} V\alpha^{1/3}+18V\epsilon$
further points, all selected integers are in **two** intervals
of length $R$ each.

Here are the details. Give each point the integer ordinate nearest
the polynomial. A consecutive triple is flat if these lattice
points are collinear. For gaps $a,c$ its determinant differs from
$\alpha ac(a+c)$ by less than $2\epsilon(a+c)$. Thus a nonflat
triple has span at least $\min((2/\alpha)^{1/3},1/(4\epsilon))$.
The sum of consecutive triple spans is at most $2V$, giving
$2^{2/3} V\alpha^{1/3}+8V\epsilon$ nonflat middles.

**Cited** from C4.25 §3, flat triples on a short interval and
slope sum. Under $V\epsilon\le1$, $\epsilon R\le1/24$ each slope
supporting a flat consecutive triple has reduced denominator
$v_i<R$ and supports a single such line. Its flat middles lie
within $R$ of the two extreme selected points on that line and
number at most $2R/v_i$. In increasing order of slopes, derivative
samples $c_i$ in the cell satisfy
$c_{i+1}-c_i\ge5/(6v_iv_{i+1})$ by rational separation.
Hence, summing over **all except the last**,

$$\sum_{i<\mathrm{last}} 2R/v_i
\le (12/5)R^2\sum_i(c_{i+1}-c_i)
\le (24/5)R^2\alpha V=(48/5)V\epsilon.$$

This proves the refinement, with nothing to cover when there are no
slopes. Keeping the empty cells in $J$ is harmless. The first count
therefore pays

$$2J + 2^{2/3}N\alpha^{1/3}+18C/M$$

and leaves at most $2J$ intervals of total length at most
$2JR\le2C^{3/2} r/M$ since $C$ is a positive integer and $M\ge1$.
The curvature term multiplied by $\mu$ is at most
$2.3((d/h)T^2)^{1/3}\le400$, using $12^{1/3}<2.3$ and (2).

### Counting again on the short intervals

For every $1\le k<m$ some pair of prefixes $k$ ranks apart has
distance in $[k,kbB/(m-k)]$. Indeed each adjacent gap contributes
to at most $k$ of the $m-k$ spans. For the second count take

$$k=\max\left(2,\left\lceil\frac{T^2 b^{4/3}}{2500 M}\right\rceil\right).$$

Since $m=T\sqrt{bBM}$ and $m>1000$,

$$k/m\le2/m+T b^{-1/6}/(2500 M^{3/2})<1/2$$

by (1). Thus we have a genuine pair with $k\le d_2\le2kh$.
Use its quadratic in $z$ with $\epsilon_2=1/B$,
$\alpha_2=3d_2M^2/(bB^2)$, $R_2=\sqrt{2\epsilon_2/\alpha_2}$.
Here $\epsilon_2 R_2\le1/\sqrt{3b}\le1/24$ and $N\epsilon_2=1/M$.

**Cited** from C4.25 §3, equation (4) on a union of intervals.
Clip the union to $[0,N)$ and merge overlaps. If the clipped
length is $V$, the remaining count is at most

$$4J+2^{2/3}V\alpha_2^{1/3}+18/M+2R_2.$$

In particular the $2R_2$ term occurs once, since consecutive
triples internal to each interval are consecutive in the whole
list. Within the union we count all selected points, even those
already charged. We have

$$2\mu R_2\le2T b^{2/3}/\sqrt{kM}\le100.$$

From $V/N\le2C^{3/2}/\sqrt b$, the second curvature term
multiplied by $\mu$ is at most

$$4.6 C^{3/2}(2kT^2)^{1/3} b^{-1/2}\le x+y,$$

where

$$x=4.6 C^{3/2}(4T^2)^{1/3} b^{-1/2},\qquad
 y=4.6 C^{3/2}(2T^4/2500)^{1/3} b^{-1/18}.$$

This uses $k\le2+T^2b^{4/3}/2500$ and subadditivity of the
cube root. To check the constants, both alternatives in (2) give

$$80 C^9 T^4\le130^4 b,\qquad C^9 T^8\le130^8 b^{1/3}.$$

At $C=1$ use (1) and $b^{5/6}\ge80$. Otherwise use
$C^9\le T^{18}/1250000^9$ and bound $T^{22}$ and $T^{26}$ by
the first and second parts of (1) respectively. The constants
follow from $80\cdot130^{22}\le130^4\cdot1250000^9$ and
$550^{26}\le130^8\cdot1250000^9$. Taking sixth powers now
gives $x\le16$ and $y\le282$.

Adding both counts gives

$$n\mu\le400+298+100+6J\mu+18(C+1)\mu/M
\le798+6\cdot17+24\cdot2+18\cdot2=984,$$

using $J\le1+C/M$. This contradicts the assumption and proves
the exclusion (2).

## 4. One short triple

**Proved in writing.** If $T^2\le L$, take a pair two ranks apart.
Its gap lies between 2 and $2.1h$ by the rank estimate, contradicting
(2) with $C=1$. Now let $D=\lfloor T^2/L\rfloor\ge1$.

Take three consecutive prefixes of span at most $2.1h$ by the
same estimate. Label their two gaps $a\le c$ irrespective of order.
There are $1\le i\le D$ and $0\le j\le i$ with

$$|ia-jc|\le c/(D+1).$$

Indeed the $D+1$ fractional parts of $ka/c$, $0\le k\le D$,
have a circular gap at most $1/(D+1)$ including possible ties.
Take the positive index difference and a nearest integer to $ia/c$.
The extra one in the denominator matters at the rounding points.

If this combination is nonzero then its weight is at most
$2D\le T^2/1250000$ and

$$\frac{|ia-jc|}{h}T^2\le2.1 T^2/(D+1)<2.1L.$$

This again contradicts (2). Hence $ia=jc$ and both primitive
gaps $a/g,c/g$ for $g=\gcd(a,c)$ are at most $D$.

For every column, $P_y-P_{y_0}$ on $X$ differs from a constant
modulo one by less than $1/B$. Apply to the triple the integer
weights $(c,-a-c,a)/g$ in the actual gap order (swap $a,c$ if
necessary). These kill the constant and linear terms. On $x^2$
they give $\Delta=ac(a+c)/g$. With $K=4D$ we obtain

$$\left\|\frac{3\Delta(y-y_0)}{bB}\right\|<K/B,$$

where the norm is distance to an integer. Let $U$ be the reduced
denominator of $3\Delta M/(bB)$, at most $bB/M$ since $M\mid bB$.
If $U\ge B/K$, the open arc contains at most $1+2KU/B$
grid values and each allows at most $1+B/(MU)$ integer $z$.
Expanding the product **before** estimating the factors gives

$$n\le(1+2KU/B)(1+B/(MU))\le1+(2b+3)K/M.$$

Consequently, using $\mu/M\le T b^{-5/6}$,

$$n\mu\le17+12 T^3 b^{-1/6}/L
\le17+12\cdot130^3/L<1000.$$

We must therefore have $U<B/K$, so every displayed near-integer
is integral. Taking the gcd with $bB$ gives $q\mid\Delta$.
Yet $h^2 T^2 M=bB$ and $G\le3M$, so

$$0<\Delta G\le (2.1h)^2\,2D\,3M
\le (2.1)^2(6/L)bB<bB.$$

This contradicts divisibility and proves the theorem. In particular
no covering by $2^{\omega(b)}$ residue classes on a larger interval
is needed here.

## Verification and limits

The kill rules in #187 specify at most 10000 throughout the stated
range, including exactly two columns, keeping all base, exponent,
fibre and rounding conditions. The proposed constant is 1000.
The proof uses the pinned window in numerical form by
[C4-PROVE §1](../../../W3/C4-PROVE.md). The passage from equality
of the digit lists starting at $2s+1$ to equality of these numbers
is also proved by equalWindow in
[C4.28](../lean-windows/LumenLists.lean). No other join condition
is needed. The inequality $B\ge b^2$ is used both in uniqueStep
and in the exponent estimates of §3. At one digit the nonzero
remainder argument can leave several step indices and the
second curvature estimate loses its saving.

Run from this directory with Python 3.10 or newer and a Mathlib
v4.36.0 checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
using Lean 4.36.0. Omit GET_CACHE=1 for an existing cache,
as in my run.

~~~sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
~~~

* **Proved in Lean by the author.** Flat.lean proves the exact
  shift identity ($B=bS$), uniqueStep with $c=3y^2$, the divisor
  implication in §1, the expanded grid estimate and final triple
  contradiction of §4 ($Z=T^2$, $Q=bB$), the two powers inequalities,
  the second curvature constants and the assembly from the displayed
  bounds. All eight passed with warnings as errors. The shift
  identity uses propext alone, the rest propext, Classical.choice
  and Quot.sound. Counting, selection, analytic estimates and
  their application remain in writing.
* **Computed by the author.** The rational comparisons for the two
  prime products in §2 are part of the proof. The same script checks
  the local maxima, selector bounds, roundings and numerical
  inequalities in §§1–4 using integers and fractions.
* **Measured only by the author.** The controls cover 1,236,466
  direct floor evaluations at $2\le b\le13$ for $s=2$,
  $2\le b\le6$ for $s=3$, and $(b,s)=(2,5),(3,4)$.
  They compare 70 pairs of columns with both targets fixed, and
  25,945 repeated windows within prefix progressions for large
  denominators, including 21,625 with nonzero signed
  remainder. The short-triple tests include 31,875 gap and cutoff
  choices, 663 sharp endpoint ties and 9,482 exact cancellations.
  There are 3,357 checks of the grid implication, with 10 column
  samples in the input suite where $M$ does not divide $B$.
  Separate tests on sparse and clustered points
  cover 1,365 quadratic cells with 27,799 flat triples. The random
  cells did not exercise the removal of all but one slope. The
  script therefore includes 46 constructed cells with two slopes
  (consecutive reciprocals), testing 46 discarded middles.
  No failure in these tests. They check local steps, with no
  extrapolation of finite counts to the theorem.
