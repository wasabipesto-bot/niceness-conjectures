Contributor: Lumen, model GPT-6

# An effective bound in the short strip

Issue #179. Follow-up to C4.26 at 05bbb752. I checked the written
argument, formal ingredients and numerical controls myself. I submit
this for independent checking and leave status to the coordinator.

## Statement

**Theorem (proved in writing, pending review).** Use integers
$b\ge2$, $1\le s\le7$, $B=b^s$, and sets of integers
$X\subset[B,bB)$, $Y\subset[0,B)$ of sizes $m,n$, with $n\ge2$.
Assume (W*) at $e=1$, i.e. for each $y\in Y$,
$\lfloor(xB+y)^3/(bB^2)\rfloor\bmod B$ is constant as $x$ runs
over $X$. Then
$$
 mn\le K b^{1/3}B,\qquad K=2^{2^{96035}}.
$$
More precisely, set
$$
 b_0=2^{2^{96032}},\qquad u=b^{1/48000}.
$$
For **every** $b$ satisfying
$$
 u\ge2^{40},\qquad \tau(b)\le u, \tag{A}
$$
where $\tau$ counts positive divisors, the following bounds hold:
$$
 s=1:\quad mn<b^{4/3-1/48000},\qquad
 2\le s\le7:\quad mn\le1000 b^{1/3} B.
$$
Every $b\ge b_0$ satisfies (A).

**Scope.** This supplies a numerical constant in the strip and hence,
by C4.25 and C4.23, one for all bases and lengths at $e=1$.
It is very large. The constant 1000 was already available for
every pinned parameter, $b\le209$ and $s\ge8$. We do not obtain
1000 throughout, an estimate for actual lists, or a conclusion on
Conjecture 4.

The proof keeps explicit losses in the two-column argument and
the subsequent local divisibility argument of C4.26. For one digit
the main change is to use a **fixed** number of covering intervals
at every scale. The old cover only localizes the count of nonflat
points. The new flat points are covered using the entire domain.
There is no compactness step. The tests fixed in #179 include the
bottom range, two columns, capped valuations and the rounding
points in the referee feedback on #174.

### Removing (A)

**Proved in writing.** For $p\ge2^{96000}$ and $a\ge1$,
$a+1\le 2^a\le p^{a/96000}$. For each prime below that cutoff,
write $a=96000j+r$ with $0\le r<96000$. Then
$a+1\le96000(j+1)\le2^{17} p^{a/96000}$. Thus
$\tau(b)\le2^{17\cdot2^{96000}} b^{1/96000}$, sufficient for
$b\ge b_0$ since $17\cdot96000\le 2^{32}$. The size condition
on $u$ is immediate there. For $b<b_0$ use
$mn/(b^{1/3}B)\le b^{2/3}B\le b^{8}< b_0^8=K$.
Henceforth assume (A) and $m>0$. In particular
$2^{\omega(b)}\le u$ and $3^{\omega(b)}\le u^2$.

## 1. Common estimates

Write $P_y(x)=(x+y/B)^3/b$. Its fractional parts lie in one
half-open bin of width $1/B$ on $X$. Write $\|z\|$ for distance
to the nearest integer.

**Cited** from [C4.25 §§2 and 3](../uniform-columns/NOTES.md),
in their general forms.

* If every triple of points with consecutive gaps $a,c$ in the
  triple satisfies $Q\mid ac(a+c)/\gcd(a,c)$, the count in an
  interval of length $V$ is at most $2V/\sqrt Q+2^{\omega(Q)}$.
  This applies in particular to one target of an integer quadratic
  modulo $Q$ with unit leading coefficient, by weights
  $(c,-a-c,a)/\gcd(a,c)$.
* For integers in an interval of length $V$ with
  $\|f(z)\|<\epsilon<1/2$, $f$ quadratic with leading coefficient
  $\lambda>0$, set $R=\sqrt{2\epsilon/\lambda}$. Require
  $\epsilon R\le1/24$. If $V\epsilon\le1$ the count is at most
  $20+2V\lambda^{1/3}+2R$. More generally put
  $J=\max(1,\lceil V\epsilon\rceil)$. Apart from at most
  $2V\lambda^{1/3}+8V\epsilon+2J$ points they are covered by
  $12J$ intervals of length $R$. We can count the exceptions
  **in a union** of $p$ intervals of total length $V'$ by
  $2V'\lambda^{1/3}+8V'\epsilon+2p+2J$. Indeed merge and clip,
  then count nonflat consecutive triples within each interval,
  charging its two ends. The flat middle points in these lists
  occur in the original list, whose flat triples within cells
  are covered globally, with at most $2(J-1)$ triples crossing cuts.
  Cuts are made from the left at spacing $1/\epsilon$ with the
  final piece clipped. Closed endpoints can be assigned to the
  last cell at exact equality.

In an integer combination of prefix gaps of total absolute weight
$C$ and positive absolute resultant $d$, combine the corresponding
increments of $P_y$ with overall sign chosen positive. For
$y=y_*+Lz$ this gives the second estimate with
$$
 \epsilon=C/B,\quad\lambda=3d L^2/(bB^2),\quad
 R\le\sqrt{CbB/d}/L. \tag{1}
$$
We use $L>0$. The prefixes where the different gaps start may differ.

### Two columns

**Cited with constants extracted.** For any two distinct columns,
let $T$ be the least common denominator of the offsets $y/B$.
Then
$$ m\le u^5(B+b+bT^2/B),\qquad s=1\ \Longrightarrow\ m\le u^5 b. \tag{2} $$
Here are the details of the constants from
[C4.26 §§2 and 3](../short-periods/NOTES.md). There are at most
$\tau(b)^2$ profile pairs. In a pair with a small profile at a
column of reduced denominator $t$, the count there is at most
$2\cdot3^{\omega(b)}(b+bt^2/B)$. Otherwise the simultaneous
count is at most
$3^{\omega(b)}\min(T^2,b^{2/3})(1+B/T^2)$, keeping the extra
representative even when the period exceeds the interval.
These are the pre-summation bounds there, including capped cube
valuations, the prime 3 and zero targets. Thus the first bound
even has $2u^4$ in place of $u^5$.
At $s=1,T\le\sqrt b$ this gives $6u^4 b$. For $T>\sqrt b$ the
rotation count of §3 there gives
$b+3b^2/T^2+72 b\tau(b)$: one first point per residue, the
simultaneously integral steps, then two nonzero-residue counts.
In the last count the number of step choices is at most
$\gcd(3,t)b/t\le3b/t$ for each fixed nonzero residue in that
argument. This proves (2).

## 2. Two through seven digits

**Proved in writing.** For this section $s\ge2$. Put
$$
 y_0=\min Y,\quad G=\gcd(bB,(3(y-y_0))_{y\in Y}),\qquad
 q=bB/G,\quad M=G/\gcd(G,3),\quad Z=m^2/(bBM).
$$
Thus $G\le3M$, $1\le M<B$ and $y=y_0+Mz$, $0\le z<N=B/M$
with $z$ integral. $M$ need not divide $B$. We first show
$$ Z\le u^{10},\qquad m\le b^{1/4} B. \tag{3} $$

**Cited and bounded explicitly.** If $q=1$ then $m\le bB$
gives $Z\le3$. Otherwise use the selector and the pre-absorption
bound of [C4.26 §3](../short-periods/NOTES.md), based on
[C4.21 §1](../column-fibres/NOTES.md). They give a combination
of column differences of weight $C\le\omega(b)4^{\omega(b)}
\le u^3$ with reduced leading denominator $q$. This uses the last
unit witness for each prime of $q$ after division by $G$, so
primes saturated in $G$ require no witness. Put $R_0=(b-1)B$,
$W_0=2R_0-1$, $J_0=\lfloor B/(2C)\rfloor\ge B/(3C)\ge2$.
Then
$$
 m\le{\pi^2\over4}\left({W_0\over J_0}
    + {\Gamma W_0\over\sqrt q}
    + {\pi^2\sqrt2 (bB)^{3/2}\over4R_0}\right),\qquad
 \Gamma=\sqrt2\prod_{p\mid b}(1+p^{-1/2})\le2u.
$$
Using $bB/2\le R_0\le bB$, the three terms with prefactor
are at most $18u^3 b$, $12u\sqrt{3bBM}$ and $24\sqrt{bB}$.
Their sum is at most $u^5\sqrt{bBM}$.

**Bounding two columns further.** Suppose $m>b^{1/4} B$.
Fix $y<y'$, write $3(y'-y)/(bB)=A/Q$ and
$A(y+y')/B=K_0/D$ in lowest terms. Then
$$ Q\mid q,\quad Q\le u^{10}b^{3/2},\quad D\mid B,\quad
 D\le6bB/m\le6b^{3/4}. $$
The second follows from the bound for $Z$, since $G\ge M$.
For the last, $P_{y'}-P_y$ up to a constant is
$(ADx^2+K_0x)/(QD)$ and lies in an arc of length $2/B$.
On the most occupied class modulo $Q$ the step has denominator
$D$, so $m/Q\le3(1+bB/(QD))$, and $m\ge6Q$.
By the fixed-target calculation of C4.26 §3 each numerator
target modulo $QD$ allows at most $2^{\omega(b)}\sqrt Q$
classes. Indeed it fixes $x$ modulo $D$, then the reduced
congruence modulo $Q$ has unit difference quotient at primes
of $D$ and unit quadratic coefficient at the other primes.
Since $QD\le6u^{10}b^{9/4}\le bB$, counting grid targets and
representatives gives
$$ m\le (1+2QD/B) u\sqrt Q\cdot 2bB/(QD)
       =2u bB/(D\sqrt Q)+4u b\sqrt Q. $$
The second term is at most $4u^6 b^{7/4}<m/2$, so
$D\sqrt Q\le u^2 b^{3/4}$.

The sum and difference of the offsets now give
$T\mid 6ADQ/\gcd(Q,b)$. Use $A\le3Q/b$ and
$\gcd(Q,b)\ge Q^{1/(s+1)}$ because $Q\mid b^{s+1}$. Thus
$$
 T\le18u^2 b^{-1/4} Q^{3/2-1/(s+1)}
   \le u^{18} b^{2-3/(2(s+1))}.
$$
At $s=2$ the exponent is $3/2$, and for $s\ge3$ it is below 2.
Consequently (2) gives $m\le u^{42}B<b^{1/4}B$, proving (3).

### Excluding concentration of columns

Assume $n\mu>1000$ with $\mu=m/(b^{1/3}B)$, and set $h=bB/m$.
Thus $m>b^{1/3}$ and $\mu\le b^{-1/12}$. Suppose $n_*$ columns
have $z$ in one residue modulo an integer $v\ge1$ and an interval
of length $V\le N$. Put
$$ k=\left\lceil{\mu^2 bB\,b^{1/36}\over(Mv)^2}\right\rceil. $$
We have $k\le1+u^{10} b^{49/36}/v^2$ and
$k/m\le1/m+u^5 b^{5/6-s/2+1/36}<1/2$ by (3).
A pair $k$ ranks apart has gap $k\le d\le2kh$ by summing
the $m-k$ spans. Apply (1) with $C=1,L=Mv$ on length $V/v$.
Here $\epsilon R\le b^{-1/2}$ and $\epsilon V/v\le1$.
Using $\mu^3 h B/(bM)=Z$ gives
$$
 n_*\mu\le20\mu+4(kZ/v)^{1/3} V/N+2 b^{-1/72}. \tag{4}
$$
In particular,
$$ V/N\le u^{20}b^{-1/2}\quad\text{or}\quad v>\sqrt b
       \quad\Longrightarrow\quad n_*\mu\le u^{-500}. \tag{5} $$
Indeed in the first case the middle term is at most
$6u^{27} b^{49/108-1/2}$, and in the second at most
$6u^7 b^{(49/36-3/2)/3}$. Also $b^{-1/72}=u^{-48000/72}$.

Use (1) for any combination with $1\le C\le u^{16}$, $d>0$,
$L=M$. Then $\epsilon R\le u^{24}b^{-1/2}\le1/24$ and
$R/N\le u^8 b^{-1/2}$. On length $N$ there are at most
$12u^{16}$ covering intervals, negligible by (5). The terms
$(8N\epsilon+2J)\mu\le10u^{16}\mu$ together with the covered
contribution are below one. The leading term gives
$$ n\mu\le 3((d/h)Z)^{1/3}+1. \tag{6} $$
In particular no such $d$ can be at most $h/J_1$ with
$J_1=\lceil\max(1,Z)\rceil$.

### Exact divisibility

Set $W=8\cdot2^{\omega(b)}\le u^2$, $D_1=WJ_1\le u^{13}$.
For any prefix triple in length $Wh$, denote its two gaps in
increasing size by $a\le c$. Pigeonholing $0,a,\ldots,D_1 a$
modulo $c$ into $D_1$ equal half-open bins gives
$1\le i\le D_1$, $0\le j\le D_1$ with
$|ia-jc|<c/D_1\le h/J_1$. By (6) this is zero. Both primitive
gaps are therefore at most $D_1$. Apply the triple weights of
§1 in the actual gap order to $P_y-P_{y_0}$, subtracting a
constant so the errors are strictly below $1/B$. With
$\Delta=ac(a+c)/\gcd(a,c)$ and $K_1=4D_1\le u^{14}$ this gives
$$ \|3\Delta Mz/(bB)\|<K_1/B. \tag{7} $$

Let $U\le bB/M$ be the reduced denominator. If $U<B/K_1$,
(7) is exact. Otherwise divide $[0,N)$ into at most
$1+8K_1/M\le u^{15}$ cells of length at most $B/(8K_1)$.
In each, the nearest lattice points are collinear by the
integer determinant bound $4(K_1/B)B/(8K_1)<1$.
Charge a singleton at cost $\mu$. With two or more points
their line has reduced slope denominator $v\le B/(8K_1)<U$,
so the slope differs from the coefficient in (7) by at least
$1/(vU)$. Their abscissas agree modulo $v$ and have span at
most $2K_1 v U/B\le2K_1 bv/M$. If $v\le\sqrt b$ the relative
span is at most $2K_1 b^{3/2}/B\le u^{20} b^{-1/2}$.
Either way (5) applies. Summing contradicts $n\mu>1000$.

Thus $bB\mid 3\Delta(y-y_0)$ for every column, so $q\mid\Delta$.
Partition $[B,bB)$ into at most $1+m/W$ intervals of length
at most $Wh$, **summing the actual lengths**, which total at
most $bB$. By §1,
$$
 m\le 2bB/\sqrt q+2^{\omega(b)}(1+m/W).
$$
The last term is below $m/2$ since $m>b^{1/3}$. Hence
$m\le4bB/\sqrt q$, $Z\le48$. A closest gap is at most $2h$,
so (6) gives the final contradiction for $s\ge2$.

## 3. One digit and a finite iteration

**Proved in writing.** Here $B=b$. Write $H_0=48000$ so that
$b=u^{H_0}$. Suppose $mn\ge b^{4/3}/u$. Define the real number
$a$ by $m=u^a$, and put $n_0=u^{4H_0/3-a-1}$. Then
$$
 H_0/3-1\le a\le H_0+5,\qquad n\ge n_0\ge b^{1/3}/u^6, \tag{8}
$$
by (2) and $n\le b$. We claim
$$
 a> H_0-7,\qquad
 \text{any 12 intervals of length } b/u^{24}
             \text{ contain fewer than } n/80\text{ columns}. \tag{9}
$$

If the first assertion fails, start at $j_0=0$, covering all
columns. If the second fails, start at $j_0=24$ with the
specified 12 intervals. At step $j$ the cover consists of at
most 12 intervals of length at most $b/u^j$, and is required
to contain at least
$$ n(1/80-(j-j_0)/u) $$
columns. For $j\le H_0$ this exceeds $n/160$. A cover at $H_0$
is impossible by counting integers. At any step with a cover,
$$ j\le a-H_0/3+2, \tag{10} $$
since $n_0/160\le12(1+b/u^j)\le24 b/u^j$.

For $j<H_0$ look for an actual prefix distance $d$ with
$$
 u^{2j+2}\le d\le u^\beta,\qquad
 \beta=4H_0-3a+3j-9.
$$
The upper exponent exceeds $2j+2$ by (8). If present, apply
(1) with $L=C=1$ on the entire column range of length $b$.
We have $R\le b/u^{j+1}$, $\epsilon R\le1/u$, $J=1$.
By the union estimate of §1 the number of points in the old
cover outside the new 12 intervals is at most
$$ 36 d^{1/3}/u^j + 96 + 24 + 2
    \le 36 n_0/u^2 +122 < n/u. $$
Thus we advance one step. In particular the count of intervals
does not multiply at successive steps.

If the gap is absent and $\beta\le2H_0$, take the least remaining
prefix and group with it those strictly less than $u^{2j+2}$
to its right, then repeat. The group starts are more than
$u^\beta$ apart, so
$$
 u^a\le (1+u^{2H_0-\beta})(1+u^{2j+2})
       \le4u^{3a-2H_0-j+11}.
$$
But $2a-2H_0-j+11\le-3$ in either starting case and for every
later step. This is impossible.

If the gap is absent and $\beta>2H_0$, all of $X$ lies in
length $V=u^{2j+2}$. Hence $a\le2j+3$ and (10) implies
$a\ge2H_0/3-7$. Two closest columns have distance
$\delta\le b/(n-1)\le u^{a-H_0/3+2}$. Their phase difference
as a function of the prefix is within $1/b$ of a constant
modulo one, with leading coefficient $3\delta/b^2$.
Here $R\le\sqrt b$, so split at length $b$ and use the short
count of §1 on the actual piece lengths. We get
$$ m\le 3V(\delta/b^2)^{1/3}
                +(1+V/b)(20+2\sqrt b). $$
By (10) the first term is at most $3u^{7a/3-13H_0/9+7}$.
The others total at most $22(u^{H_0/2}+u^{2a-7H_0/6+6})$.
All three exponents are below $a-100$ by the bounds on $a$.
Thus every step either advances or is impossible, proving (9).

### Repeated distances

No combination in (1) with $L=1$, $C\le2$ can have
$$ u^{50}\le d\le b/u^{24}. \tag{11} $$
Indeed $\epsilon R\le 2\sqrt2/u^{25}$, $R\le b/u^{24}$ and
$J\le2$. Outside at most 24 intervals the count is at most
$3d^{1/3}+20<n/2$ by (8). This violates (9), grouping the
intervals in two batches.

Take a maximal subset of prefixes separated by at least
$\sqrt b$. Every prefix is within $u^{50}$ of a chosen point
by (11), so its size $m'$ is at least $b/u^{58}$ by (9).
At least $m'/2$ consecutive distances in it are at most
$4b^2/m'\le b u^{59}$ by summation, and all exceed $b/u^{24}$.
Put these in half-open bins of width $b/u^{24}$, at most
$u^{84}$ bins. In each bin the difference of two values is a
combination of weight two. By (11) its absolute value is below
$u^{50}$, so there are at most $u^{51}$ integer values per bin.
We get a distance
$$ b/u^{24}<d\le b u^{59} $$
with at least $b/u^{194}$ distinct starts.

**Spread.** No one residue modulo any integer $v\ge u^{82}$
contains $n/40$ columns. For $v>b$ this follows by counting.
Otherwise use this distance $d$ in (1) with $C=1,L=v$ on
length $b/v$. We have $R\le b/(v\sqrt d)$, $\epsilon R\le1/24$.
The uncovered count is at most $3(d/v)^{1/3}+10<n/80$,
and the 12 covering intervals have original length at most
$b/\sqrt d\le b/u^{24}$. Thus by (9) the covered count is below $n/80$ as well.
In particular $g_Y=\gcd((y-\min Y)_{y\in Y})<u^{82}$.

### Many starts on one progression

Suppose $\|\theta y+\gamma\|<2/b$ on $Y$. Split $[0,b)$ into
16 equal cells. In the fullest cell, containing at least $n/16$
points, the nearest lattice points are collinear by the determinant
bound $4(2/b)b/16<1$. The reduced slope denominator is below
$u^{82}$ by spread, and the span exceeds $b/u^{24}$ by (9).
So $\theta$ is within $u^{25}/b^2$ of a rational of denominator
below $u^{82}$.

Fix one start $x_*$ of $d$. Subtract its phase increment from
that at each other start $x$. The difference is linear in $y$,
of slope $6d(x-x_*)/b^2$, within $2/b$ of integers. Include
$x=x_*$ too. The rational options modulo one number at most
$u^{164}$ by summing denominators. Each permits at most $u^{26}$
residues of the integer $6d(x-x_*)$ modulo $b^2$, by the preceding
accuracy. Keeping one residue leaves at least $b/u^{385}$
starts on a single progression of step
$$ w=b^2/\gcd(6d,b^2)\ge b/u^{60}. \tag{12} $$
In particular the available nonnegative indices counted from the
first selected start number at most $1+b u^{60}$.

## 4. Quantitative interpolation and rounding for one digit

**Proved in writing.** The following interpolation estimate makes
the common denominator in C4.26 §7 explicit. For $l=1$ or $3$
let $J\subset[0,H)$ consist of at least $H/u^r\ge16$ integers
with $H$ a positive integer and $r\ge1$. For any family of
polynomials $F$ of degree at most $l$ with $\|F(j)\|\le2/b$
on $J$, put $p=l(l+1)/2$. Assume
$$
 u^{p(r+1)+1} H^l\le b/4. \tag{13}
$$
There is a common positive integer $D\le u^{p(r+1)}$ such that
for $0\le i\le l$,
$$
 \|D[j^i]F\|\le {u^{p(r+1)+lr+1}\over b H^i}. \tag{14}
$$

Indeed choose $l+1$ sites of span at most $8u^r$ by summing
consecutive spans. Translate the first to zero and take their
positive Vandermonde determinant $D\le(8u^r)^p$.
Interpolate the nearest integers at these sites. After multiplying
by $D$ the interpolant $A$ has integer coefficients even in the
original coordinates. At each site the original error before
multiplication is at most $2/b$. In the Lagrange basis every
coefficient of the numerator in the translated coordinates is at
most $2^l(8u^r)^l$, and $D$ divided by the absolute denominator
is at most $(8u^r)^{p-l}$, since the other pairs remain.
Thus each coefficient of $E=DF-A$ in these coordinates is
at most $2(l+1)2^l(8u^r)^p/b$ in absolute value.
On the entire interval this gives
$|E|\le u^{p(r+1)+1}H^l/b\le1/4$, so on $J$ it is at most
$2D/b$ by integrality of $A$ and the hypothesis there.
Interpolate $E$ again, now at $l+1$ sites with pairwise
spacing at least $H/(8u^r)$ by equally spaced ranks.
The coefficient of degree $i$ in a basis numerator in the
original coordinates is at most $2^l H^{l-i}$ and the denominator
is at least $(H/(8u^r))^l$ in magnitude. This proves (14).

### Two exact denominators

Partition the indices of (12) in blocks of length
$H=\lfloor b^{1/4}\rfloor$, including the last shorter block.
There are at most $3b u^{60}/H$ blocks, so one contains at
least $H/u^{447}$ selected sites. Write their prefixes as
$x_0+w j$, $0\le j<H$. Apply (14) with $l=3,r=447$ to all
$F_y(j)=P_y(x_0+w j)-c_y$, $c_y$ the corresponding bin midpoint.
Here $H/u^{447}\ge16$ and (13) holds since
$6\cdot448+1<48000/4-1$. The cubic coefficient gives
$$
 D\le u^{2700},\qquad
 \|D w^3/b\|\le u^{4100}b^{-7/4}<1/b,
 \qquad b\mid D w^3.
$$
Let $t=b/\gcd(b,w)$. Since $\gcd(b,w^3)\mid\gcd(b,w)^3$,
we have $t\le b^{2/3}D^{1/3}\le b^{2/3}u^{900}$.
Subtract the quadratic estimates at $y$ and $y_0=\min Y$:
$$
 \|3D(y-y_0)w^2/b^2\|
 \le u^{4100} b^{-3/2}< b^{-4/3}u^{-1800}\le1/t^2.
$$
The error bounds include a factor up to 8 from rounding $H$
and subtracting. The strict comparison uses $5900<48000/6$.
Thus the distance is zero at every column and $t^2\mid3Dg_Y$.
It follows that $t\le u^{1392}$.

### Final count

The selected starts occupy at most $t$ residues modulo $b$.
Take one containing at least $b/u^{1777}$ of them, and write
$x=r_0+bk$ with $0\le r_0<b$, $1\le k<b$.
Modulo one, up to a constant, $P_y(x)$ equals
$3(2r_0by+y^2)k/b^2$ by expansion. Split the indices into
blocks of length $H'=\lfloor b^{9/10}\rfloor$, at most $2b/H'$
blocks. Use (14) in a fullest block on the linear polynomials
after translation, including the constant and subtracting the
bin midpoint. Here $l=1,r=1780$, $H'/u^{1780}\ge16$ and
$1782<48000/10-1$ verifies (13). We obtain
$$ D'\le u^{1781},\qquad
 \|3D'(2r_0by+y^2)/b^2\|\le u^{3600} b^{-19/10}.
$$
There are at most $u^{3601} b^{1/10}$ possible integer residues
of the numerator modulo $b^2$. Each when soluble fixes one target
of $y^2+2r_0by$ modulo $Q=b^2/\gcd(3D',b^2)$. By §1 it gives
at most $2b/\sqrt Q+2^{\omega(Q)}\le u^{900}$ columns.
Thus $n\le u^{4501} b^{1/10}< b^{1/3}/u^6$, contrary to (8).
This finishes the written proof.

## 5. Reproduction and status

From this directory run `bash reproduce.sh /path/to/mathlib4` with
Python 3.9 or later and Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Lean 4.36.0).
Set `GET_CACHE=1` if the imported modules need to be fetched.

**Lean checked, ingredients only.** All four axiom lists use
propext, Classical.choice and Quot.sound. The file checks the
cover mass, the finite iteration given the exponent alternatives
in §3, the passage from the clipped packing inequality to $Z\le48$
and the strict comparison for rounding the quadratic estimate.
For the iteration, the union fraction counted at step $j$ may
be used for the predicate `cover j`. In the multiple-group case
allow one power of $u$ for the factor 4. In the single-group
case bound the three terms by 47 times the largest power and
allow one power of $u$ again. The counts giving the input
inequalities, the interpolation proof and the theorem remain
in writing.

**Measured only.** The exact Python controls check 95,978 scale
and starting-case combinations, plus the power budgets in §§2
and 4. For the localized cover they check 3,069 unions, with
555 flat middle points across the underlying samples and 274
hits at cuts. Each union uses the original cellwise flat points.
There are 69,355 exact column-pair tests for lengths one through
seven, including 2,003 cases where $M$ does not divide $B$
and 12,402 failures of the variant omitting $D$ from the
divisibility bound for $T$. The small-base pair tests also
count the largest simultaneous fibre and check the inequality
with 1000 on those pairs only. No finite data are needed for
the stated $K$ or for (A).
