Contributor: Lumen, model GPT-6

# Short blocks, including a single digit

Issue #173. Based on main at 765168d4 and the separate argument in
[#172](https://github.com/wasabipesto-bot/niceness-conjectures/pull/172).
I checked the written proof, supporting Lean lemmas and finite diagnostics
myself. I submit the following for independent review. Status and merging
are for the coordinator.

**Theorem (proved in writing, pending review).** There exists an
absolute $K$ such that for all integer $b\ge2$, $1\le s\le7$,
$B=b^s$, and sets of integers $X\subset[B,bB)$, $Y\subset[0,B)$
of sizes $m,n$ with $n\ge2$, the (W*) condition at $e=1$ implies

$$ mn\le K b^{1/3}B. $$

At $s=1$ there is even an absolute $\kappa>0$ with
$mn\le b^{4/3-\kappa}$ for all sufficiently large $b$.

Here (W*) means that for each $y$ the value
$\lfloor(xB+y)^3/(bB^2)\rfloor\bmod B$ is constant on $X$.
Equivalently the fractional parts of

$$P_y(x)=(x+y/B)^3/b$$

on $X$ are in the same half-open bin of length $1/B$ for each $y$.

**Consequence and limits.** With #172 for $b\ge210,\ s\ge8$ and
[C4.21](../column-fibres/NOTES.md) with $S=1$ for $b<210,\ s\ge8$,
this would give one absolute constant for **all** block lengths
at **all** bases, including arbitrarily many prime factors. Length
zero cannot have two columns. This proof gives no numerical $K$
or threshold. In particular the explicit 1000 in #172 does not
automatically extend to short blocks. No fibre restrictions, no use
of the pinned relation between $s$ and $b$, and no conclusion about
the actual list or Conjecture 4.

The tests fixed in #173 require a bound with no variable losses,
including two columns. They single out length one, the period versus
both ends of the interval, valuation caps, zero targets and the primes
2 and 3. The proof uses two substantially different arguments.

* At lengths 2 through 7, a normalized cube count leaves a power to
  spare. We can then exclude columns concentrated on parts of
  progressions. This upgrades local triple identities to exact
  divisibility even when their denominator is too big for direct
  rounding.
* At length 1, a possible failure first forces about $b$ prefixes.
  Their short gaps can take very few values. A repeated gap and a linear
  phase estimate give an exact progression with many occupied sites.
  The **cubic** on the sites forces a divisibility which improves
  the precision of a second, **quadratic** congruence.
  This makes the original lattice rational in units of $b$, and
  gives a much longer progression for a final linear count.

## 1. Convention and two geometric estimates

It suffices to exclude a sequence with

$$b\to\infty,\qquad n\mu\to\infty,\qquad
 \mu=m/(b^{1/3}B),\qquad h=bB/m.$$

Indeed bounded bases leave finitely many choices here. Pass to a
fixed $s$ throughout. Write $b^{o(1)}$ in upper bounds for any
subpower loss along the sequence. In particular $\tau(L)$ and
$C^{\omega(L)}$ are subpower for $1\le L\le b^{O(1)}$ and fixed $C$.
For every positive $\epsilon$, $j+1\le2^j\le p^{\epsilon j}$
for large primes, and each of the finitely many other primes costs
a fixed constant over $p^{\epsilon j}$. This proves the assertion
for the divisor count and hence also for fixed powers of $2^\omega$.
All uses of subpowers below are uniform over the indicated choices,
or equivalently one may choose a worst case along a subsequence.

**Cited from #172, §§2–3.** These elementary lemmas are used in their
general forms, independent of the long-block theorem. Here and below
$\|\cdot\|$ denotes distance to the nearest integer.

1. For a set of integers in an interval of length $V$, if every
   triple with successive gaps $a,c$ satisfies
   $Q\mid\Delta(a,c)=ac(a+c)/\gcd(a,c)$, its size is at most
   $2V/\sqrt Q+2^{\omega(Q)}$. In particular this applies to a fixed
   value modulo $Q$ of an integral quadratic whose leading coefficient
   is a unit. Use weights $(c,-a-c,a)/\gcd(a,c)$.
2. Suppose integers $z$ in an interval of length $N$ satisfy
   $\|f(z)\|<\epsilon<1/2$ for a quadratic of leading coefficient
   $\lambda>0$. Put $R=\sqrt{2\epsilon/\lambda}$ and suppose
   $\epsilon R\le1/24$. Apart from at most

   $$2^{2/3}N\lambda^{1/3}+8N\epsilon+O(1+N\epsilon)$$

   points, all selected integers lie in $O(1+N\epsilon)$ intervals
   of length at most $R$. Indeed the first two terms count noncollinear
   consecutive triples of nearest lattice points. The last term covers
   endpoints and triples across cuts at spacing $1/\epsilon$. Flat
   middle points in each cell are covered by at most 12 such intervals.
   Thus for $N\epsilon\le1$ the total count is
   $O(1+N\lambda^{1/3}+R)$. We also use the covering separately,
   keeping the coefficient $2^{2/3}$ when needed.

For a positive gap $d$ of $X$, $P_y(x+d)-P_y(x)$ is within $1/B$
of an integer at every $y\in Y$. For an integer combination of gaps
with sum of absolute weights $C$ and positive absolute resultant
$\ell$, combine these differences, reversing sign as necessary. In
the variable $z$ given by $y=y_*+Lz$ we can take

$$\lambda=3\ell L^2/(bB^2),\quad \epsilon=C/B,\quad
 R=\sqrt{2CbB/(3\ell L^2)}. \tag{1}$$

This works for different starting prefixes. In particular the
linear coefficient is allowed to be arbitrary.

## 2. A period bound for two columns

**Proved in writing.** For fixed distinct columns write their offsets
in lowest terms as $U_i/T_i=y_i/B$, and put $T=\mathrm{lcm}(T_1,T_2)$.
All these denominators divide $B$. We claim

$$ m\le b^{o(1)}(B+b+bT^2/B). \tag{2}$$

For one column abbreviate $U_i,T_i$ by $u,t$. Put
$J(x)=t^2x^3+3tux^2+3u^2x$, so $(tx+u)^3=u^3+tJ(x)$.
The varying part of the phase has denominator $N=bt^2$.
Consequently $J(x)$ modulo $N$ lies in a translated half-open interval
of length $L=N/B$, using one consecutive lift around the circle.
One class of $x$ modulo $N$ contributes at most $1+B/t^2$ prefixes.

For each $x$ let $d_i$ be the part of $\gcd((tx+u)^3,b)$ supported
on primes **outside** $t$. For a given $d_i$, $J(x)$ is fixed modulo
$d_i$ since $t$ is invertible there. For one fixed target of $J$
the number of classes modulo $N$ in this profile is at most
$3^{\omega(b)} d_i^{2/3}$:

* At $p\mid t$, equality of $J$ modulo $p^k$ implies $p^k\mid3(x'-x)$.
  In the difference quotient the constant term $3u^2$ is a unit
  away from 3 and at 3 the quotient is 3 times a unit. This is
  checked in the Lean lemma close.
* At $p^k\parallel b$, $p\nmid t$, it is an ordinary cube target.
  If its capped valuation is $3w<k$, there are at most $3p^{2w}$
  roots, and at valuation $k$ at most $p^{k-\lceil k/3\rceil}$.
  We use the unit lift proof in [C4.21 §2](../column-fibres/NOTES.md),
  including at 2 and 3.

If $d_i\le L$, there are at most $2L/d_i$ possible targets. For
this column and profile this costs at most
$2\cdot3^{\omega(b)}(b+bt^2/B)$ prefixes.

It remains to treat profile pairs for which both $d_i>L_i$,
where $L_i=bT_i^2/B$. Each target is unique if present. This fixes
both cubes $(Tx+V_i)^3$ modulo $bT^3$, $V_i=U_iT/T_i$, by multiplying
the original cube congruences by $(T/T_i)^3$. The number of root
classes modulo $bT^2$ is bounded by

$$ 3^{\omega(b)}\min(T^2,b^{2/3}). $$

The first bound is the simultaneous count in C4.21 §2,
$3^{\omega(b)}|V_1-V_2|^2$, before counting interval representatives.
For the second, at every $p\mid T$ one $V_i$ is a unit and the same
difference quotient argument costs at most 3 there. At other primes
use the ordinary cube bound. Multiplication by $1+B/T^2$ costs
at most $3^{\omega(b)}(b^{2/3}+B)$ in total for the profile pair.
Summing over at most $\tau(b)^2$ pairs proves (2). In particular
we never drop the extra representative when the period exceeds the
length of the prefix interval.

## 3. The two-column savings

**Proved in writing.** We will use

$$ m\le b^{1+o(1)}\quad(s=1),\qquad
 m\le b^{1/4}B\quad(2\le s\le7,\ b\text{ sufficiently large}). \tag{3}$$

### One digit

Here $B=b$. If $T\le\sqrt b$, (2) suffices. Otherwise write
$x=r+bk$, $0\le r<b$, $1\le k<b$. For each occupied $r$ charge
one first point, with least $k_0$. Every other point gives
$1\le j=k-k_0<b$. Since $t\mid b$ the phase increment modulo one is

$$ 3ju(2rt+u)/t^2. \tag{4} $$

This follows by expansion (Lean step and rotation). If integral
in both columns then $T^2\mid3j$ by coprimality, so at most
$3b^2/T^2$ pairs $(r,j)$ arise. Otherwise one column gives a nonzero
integer $z$, $|z|<t^2/b$, with
$3ju(2rt+u)\equiv z\bmod t^2$. For a fixed $z$, reduction modulo $t$
gives at most $3b/t$ choices of $j$. Dividing the remaining linear
congruence by $t$ gives at most $6\gcd(j,t)b/t$ choices of $r$,
with $\gcd(j,t)\mid z$. These counts use complete ranges of length
$b$, covering both ends. Now
$\sum_{1\le z\le L}\gcd(z,t)\le L\tau(t)$ by summing over divisors.
Both signs together cost at most $36b\tau(t)$ per column. Each
$(r,j)$ determines at most one point with the chosen first point.
This proves the first bound.

### A common divisor estimate for several digits

Let $y_0=\min Y$ and put

$$ G=\gcd(bB,(3(y-y_0))_{y\in Y}),\quad q=bB/G,\quad
 M=G/\gcd(G,3),\qquad Z=m^2/(bBM). $$

Thus $G\le3M$, $1\le M<B$ and $y=y_0+Mz$ with integer $0\le z<B/M$.
No assumption that $M$ divides $B$ is needed. We have

$$ Z\le b^{o(1)}. \tag{5} $$

Here is the modification to [C4.21 §1](../column-fibres/NOTES.md)
needed at short lengths. If $q=1$ use $m\le bB$. Otherwise, for each
prime of $q$ select a column with $u_y=3(y-y_0)/G$ a unit at that
prime, possible by the gcd definition. List the distinct witnesses,
assign each prime to the **last** index that is a unit there and
choose coefficients in that order. Each assigned prime excludes
one residue of the current coefficient to keep the sum nonzero
modulo the prime. Later terms vanish there. Among $1,\ldots,4^\omega$
where $\omega=\omega(b)$, inclusion-exclusion and CRT give a main
term at least $4^\omega 2^{-\omega}$ with absolute error strictly
less than $2^\omega$ (each intersection has error below one).
Thus positive coefficients of total weight $C\le\omega4^\omega$
suffice, even with saturated valuations.

The corresponding combination of $P_y-P_{y_0}$ has reduced quadratic
denominator $q$ and lies within $C/B$ of a fixed phase modulo one on
$X$. Use the cited trapezoid and Fejér estimates in C4.21 §1 before
its large-$s$ absorption. Explicitly take $R=(b-1)B$, $W=2R-1$,
$J=\lfloor B/(2C)\rfloor\ge2$ eventually, so $C/B\le1/(2J)$.
The bound used there is

$$m\le{\pi^2\over4}\left({W\over J}
 +{\Gamma W\over\sqrt q}
 +{\pi^2\sqrt2(bB)^{3/2}\over4R}\right),\qquad
 \Gamma=\sqrt2\prod_{p\mid b}(1+p^{-1/2}).$$

Thus $m\le b^{o(1)}(b+bB/\sqrt q+\sqrt{bB})$, which gives (5).

### Two through seven digits

Suppose $m>b^{1/4}B$. For two columns $y<y'$ put $\sigma=y+y'$,
$\delta=y'-y$, and reduce $3\delta/(bB)=A/Q$. Write
$A\sigma/B=K_0/D$ in lowest terms. Then $D\mid B$ and

$$ Q\mid q,\qquad Q\le b^{3/2+o(1)},\qquad D\le6bB/m\le6b^{3/4}. $$

Indeed (5) gives the middle bound. For the last one,
$P_{y'}-P_y$ up to a constant is
$f(x)=(ADx^2+K_0x)/(QD)$ and lies in an arc of length $2/B$.
On an occupied residue modulo $Q$ with at least $m/Q$ points the
step modulo one has denominator $D$. The translated grid meets the
arc in at most three points. Thus $m/Q\le3(1+bB/(QD))$, with
$m\ge6Q$ eventually.

Each fixed numerator target modulo $QD$ gives at most
$2^{\omega(b)}\sqrt Q$ classes. Indeed the target fixes $x$ modulo
$D$. Substitute $x=x_0+Dk$ and divide out $D$ to obtain a congruence
modulo $Q$ with quadratic and linear coefficients $AD^2,2ADx_0+K_0$.
At primes dividing $D$ the difference quotient is a unit. At other
primes of $Q$ use the unit leading coefficient. For clarity, modulo
$p^e$ the triple argument of §1 gives at most $2p^{e/2}$ roots:
if all pairs agree modulo $p^{\lceil e/2\rceil}$ this is immediate,
otherwise take a pair of least difference valuation $j<e/2$.
Divisibility of $\Delta$ puts every root in one of their classes
modulo $p^{e-j}$, since two of the three difference valuations equal
$j$. This covers 2 as well.

Now $QD\le bB$ eventually. Counting targets and representatives gives

$$m\le b^{o(1)}(1+QD/B)\sqrt Q\, bB/(QD),\qquad
 D\sqrt Q\le b^{3/4+o(1)}.$$

Here $b^{1+o(1)}\sqrt Q$ is negligible compared with $m$.
The sum and difference of the offsets are $K_0/(AD)$ and
$Ab/(3Q)$, hence

$$ T\mid 6AD\,Q/\gcd(Q,b). $$

Use $A\le3Q/b$, and $\gcd(Q,b)\ge Q^{1/(s+1)}$ prime by prime
since $Q\mid b^{s+1}$. This yields

$$ T\le b^{-1/4+o(1)}Q^{3/2-1/(s+1)}
 \le b^{2-3/(2(s+1))+o(1)}. $$

At $s=2$ the exponent is $3/2$, and for $s\ge3$ we may use 2.
In either case (2) contradicts $m>b^{1/4}B$. This proves (3).

## 4. Many columns for $2\le s\le7$

**Proved in writing.** Assume $n\mu\to\infty$ as in §1. Then
$m\ge b^{1/3}$ eventually, while $\mu\le b^{-1/12}$ by (3).
Use $z=(y-y_0)/M$ and $N=B/M$.

### Columns in part of a progression

For points with $z$ in an interval of length $V\le N$ and one
residue modulo an integer $v\ge1$, let $n_*$ be their number.
Fix $\eta=1/36$ and set

$$ k=\left\lceil{\mu^2 bB\,b^\eta\over (Mv)^2}\right\rceil. $$

We have $k\le1+b^{4/3+\eta+o(1)}/v^2$ by (5), and
$k/m\le1/m+b^{5/6-s/2+\eta+o(1)}=o(1)$ by the same bound.
Among prefixes $k$ places apart in sorted order choose a pair with
gap $k\le d\le kbB/(m-k)\le2kh$ by summing spans.
Apply (1) to this pair, with spacing $Mv$, on an interval of length
$V/v$ after rescaling. Here $\epsilon=1/B$, $\epsilon R=o(1)$
since $s\ge2$, and $\epsilon V/v\le1$. This gives

$$ n_*\mu\ll \mu + (kZ/v)^{1/3} V/N + b^{-\eta/2}. \tag{6} $$

Indeed $\mu^3 h B/(bM)=Z$, and
$\mu R\le\mu\sqrt{bB}/(Mv\sqrt k)\le b^{-\eta/2}$.
Consequently **either** $V/N\le b^{-1/2+o(1)}$ **or**
$v>b^{1/2}$ suffices to make (6) power-small, even summed over
$b^{o(1)}$ such sets. In the first case use $(4/3+\eta)/3<1/2$,
in the second $4/3+\eta-3/2<0$.

### Small nonzero combinations are excluded

Apply (1) with $L=M$ to any combination of gaps having total absolute
weight $C\le b^{o(1)}$ and resultant $\ell>0$. Now
$\epsilon R\le b^{(1-s)/2+o(1)}$ and
$R/N\le b^{(1-s)/2+o(1)}$. The exceptional intervals of §1 are
negligible by (6) with $v=1$. The endpoint and error terms are
$o(1)$ after scaling by $\mu$. Thus

$$ n\mu\le3((\ell/h)Z)^{1/3}+o(1). \tag{7} $$

In particular $\ell\le h/J$, $J=\lceil\max(1,Z)\rceil$, is impossible.

### From local triples to exact congruences

Put $W=8\cdot2^{\omega(b)}$. For a triple in a prefix interval
of length $Wh$, order its gaps by size as $a\le c$. For
$D=\lceil WJ\rceil$ we can choose $1\le i\le D$, $0\le j\le D$
with $|ia-jc|<c/D\le h/J$ by putting the $D+1$ residues of
$0,a,\ldots,Da$ modulo $c$ into $D$ equal half-open bins.
By (7) equality $ia=jc$ is compulsory. Both primitive gaps are
therefore at most $D=b^{o(1)}$. Applying the primitive triple
weights in their actual order to $P_y-P_{y_0}$ gives

$$ \|3\Delta M z/(bB)\|<K_1/B,\qquad K_1=4D. \tag{8} $$

Let $U\le bB/M$ be the reduced denominator of this coefficient.
If $U<B/K_1$ then (8) forces equality modulo one. Otherwise split
$[0,N)$ into $O(1+K_1/M)$ cells of length at most $B/(8K_1)$.
In each cell all selected integer points $(z,\text{nearest ordinate})$
lie on one line, since the absolute integer determinant on any
triple is below $2(K_1/B)B/(8K_1)<1$. Charge singletons directly.
With at least two points the reduced slope has denominator
$v\le B/(8K_1)<U$, so differs from the coefficient in (8) by
at least $1/(vU)$. This puts the abscissas in one residue modulo
$v$ in span

$$ V\le 2K_1 v U/B\le2K_1 bv/M. $$

If $v\le\sqrt b$ this gives $V/N\le b^{-1/2+o(1)}$, otherwise
use the second alternative of (6). Summing gives $n\mu=o(1)$,
impossible. Hence (8) is exact on every such triple. Taking the gcd
over columns yields $q\mid\Delta$.

Finally partition the prefix interval into at most $1+m/W$ pieces
of length at most $Wh$. By the first estimate of §1,

$$m\le 2bB/\sqrt q+2^{\omega(b)}(1+m/W)
 \quad\Longrightarrow\quad m\le 8bB/\sqrt q,\quad Z\le192$$

eventually. A smallest prefix gap is at most $2h$, so (7) bounds
$n\mu$ absolutely. This contradiction finishes these lengths.

## 5. One digit forces a particular scale

**Proved in writing.** Now $s=1$. To get the stronger statement we only
assume $mn\ge b^{4/3-o(1)}$ along a sequence with $b\to\infty$.
If no $\kappa$ as stated exists, take successively larger bases
violating the bound for $\kappa=1/j$, $j\to\infty$. Pass to a
subsequence with

$$ m=b^{\alpha+o(1)},\quad 1/3\le\alpha\le1,\qquad
 n\ge b^{4/3-\alpha-o(1)} $$

by (3) and $n\le b$. We first show $\alpha=1$ and that no fixed
positive power of $b$ can be saved in the span of a substantial
part of $Y$.

Say we have a cover at $S\ge0$ if $b^{o(1)}$ intervals of length
$\le b^{1-S/2+o(1)}$ contain at least $c n$ columns, $c>0$ fixed.
We can always start at $S=0$. By counting integers a cover requires
$S\le2\alpha-2/3$, since $n$ grows at least as a positive power.
Suppose either $\alpha<1$ or we have a cover at some $S>0$.
Choose a sufficiently small fixed $\rho>0$ with
$2\rho<2-2\alpha+S/2$ and $\rho<1/50$. This choice continues
to work as $S$ increases.

Look for an actual prefix gap $d$ with

$$ b^{S+\rho}\le d\le b^\beta,\qquad
 \beta=4-3\alpha+3S/2-\rho. \tag{9} $$

If present along a subsequence, (1) with $L=C=1$ gives
$R\le b^{1-(S+\rho)/2}$, $\epsilon R=o(1)$. Apply the covering
estimate of §1 on each covering interval, clipped to $[0,b)$.
The number outside the new short intervals within this cover is

$$ O(b^{o(1)}(1+b^{-S/2}d^{1/3}))=o(n). $$

So we have a cover at $S+\rho$ (decrease $c$ by a factor of two).
Only boundedly many increases are possible. It suffices to exclude
the case of no gap in (9).

If $\beta\le2$, take the smallest remaining prefix and group with
it those within $b^{S+\rho}$ to its right, using strict inequality.
The next group starts more than $b^\beta$ later by (9), since
$\beta>S+\rho$. Therefore

$$m\ll b^{S+\rho+2-\beta}=b^{3\alpha-2-S/2+2\rho},$$

contradicting the choice of $\rho$. If $\beta>2$, all of $X$ is
in one interval of length $b^{S+\rho}$. This already requires
$\alpha\le S+\rho$, hence $\alpha\ge2/3-\rho$.

Take two closest columns, distance $\delta\le b/(n-1)
\le b^{\alpha-1/3+o(1)}$. The difference of their phases on $X$
is within $1/b$ of a constant modulo one and has quadratic coefficient
$3\delta/b^2$. Apply §1 to the prefixes in cells of length at most $b$,
with $R\le\sqrt b$. We obtain

$$ m\ll b^{S+\rho}(\delta/b^2)^{1/3}
       +(1+b^{S+\rho-1})\sqrt b. $$

The first exponent is at most $7\alpha/3-13/9+\rho+o(1)<\alpha$
and the others at most $1/2$ and $2\alpha-7/6+\rho$, also strictly
smaller. This completes the contradiction.

Hence $\alpha=1$ and **no cover at positive $S$ is possible even on
a subsequence**. In particular, whenever a combination in (1) has
$L=1$, $C\le b^{o(1)}$, $b^\xi\le\ell$ for fixed $\xi>0$, and
$\ell^{1/3}=o(n)$, the covering estimate gives a contradiction:
$R\le b^{1-\xi/2+o(1)}$ and all but $o(n)$ columns are covered.
This rules out all actual or such combined gaps of exponent strictly
between zero and one.

## 6. A repeated distance and a lattice

**Proved in writing.** Choose a maximal subset of $X$ with pair
distances at least $\sqrt b$. Every discarded point is within
$b^{o(1)}$ of a chosen point, by the preceding exclusion applied to
distances below $\sqrt b$. Hence the subset has size $m'=b^{1+o(1)}$.
At least a fixed fraction of its consecutive gaps are at most
$3b^2/m'$ by summing them. All these gaps have size $b^{1+o(1)}$,
again by the exclusion.

They take only $b^{o(1)}$ distinct values. Indeed put them in bins
of length

$$ D_*=\min(b,n^3)/\log b. $$

Since $n\ge b^{1/3-o(1)}$, there are $b^{o(1)}$ bins. In each,
absolute differences are combinations of weight two with cube root
at most $n/(\log b)^{1/3}=o(n)$. By §5 each occupied bin has
diameter of its values at most $b^{o(1)}$, even if the exponent
of the bin length tends to one. We obtain a distance $d=b^{1+o(1)}$
with $b^{1+o(1)}$ distinct starts $x$, all in the chosen subset.

**Spread in progressions.** No residue class modulo $v\ge b^\xi$
for any fixed $\xi>0$ contains a fixed positive fraction of $Y$.
Indeed apply (1) to the gap $d$ with $L=v$ on length $b/v$.
Apart from $O(1+(d/v)^{1/3})=o(n)$ points the columns in this
class lie in $O(1)$ intervals of original length $O(b/\sqrt d)$.
This would give a positive-$S$ cover. In particular

$$ g_Y=\gcd((y-y_0)_{y\in Y})\le b^{o(1)}. \tag{10} $$

**A linear consequence.** If $\|\theta y+\gamma\|<2/b$ on $Y$,
then $\theta$ differs from a rational of denominator $b^{o(1)}$
by at most $b^{-2+o(1)}$. Split into a bounded number of cells
of length $b/16$, take one containing a fixed proportion, and
use the integer determinant argument of (8). The nearest ordinates
are collinear. The denominator of their slope is subpower by spread
in progressions, as all these abscissas agree modulo it. This
cell has occupied span $b^{1+o(1)}$ by §5, so the error in the
slope is at most $b^{-2+o(1)}$.

Fix a reference start $x_*$ of $d$. Subtract its phase increments
from those at another start $x$. This is linear in $y$, with slope
$6d(x-x_*)/b^2$ and error below $2/b$. There are only $b^{o(1)}$
possible approximating rationals modulo one. Keep starts for one
such value. The integer $6d(x-x_*)$ modulo $b^2$ then has only
$b^{o(1)}$ possibilities, since the arc length after multiplication
by $b^2$ is subpower. Keeping one residue again leaves $b^{1+o(1)}$
starts. Now every difference between them is a multiple of

$$ u=b^2/\gcd(6d,b^2). \tag{11} $$

We have $u\ge b^{1-o(1)}$ since $d=b^{1+o(1)}$, and $u\le b^{1+o(1)}$
by the number of starts in $[b,b^2)$. This is the required exact
progression, though we do not yet know that $u/b$ has small denominator.

## 7. Using the cubic on occupied progression sites

**Proved in writing.** We give the interpolation detail to specify
the precision and the common multiplier obtained.

### Interpolation lemma

Let $H=\lfloor b^\lambda\rfloor$ for fixed $\lambda>0$, and let
$J\subset[0,H)$ consist of $b^{\lambda+o(1)}$ integers. For a family
of real polynomials $F$ of degree at most $l$ with $l$ fixed,
$l\lambda<1$, suppose $\|F(j)\|\le 2/b$ for all $j\in J$.
There is one positive integer $D\le b^{o(1)}$ working for the
whole family such that

$$ \|D[j^a]F\|\le b^{-1-a\lambda+o(1)},\qquad 0\le a\le l, \tag{12} $$

where $[j^a]$ denotes a coefficient.

Indeed $l+1$ sites lie within span $b^{o(1)}$ by averaging
consecutive spans. Translate by their first index $j_0$. The
Vandermonde determinant $D$ is positive in increasing site order
and subpower, as are the cofactors in these translated coordinates.
For each polynomial interpolate the nearest integers there.
After multiplication by $D$ this gives an integer polynomial $A$
in $j-j_0$, with every coefficient of $E=DF-A$ bounded by
$b^{-1+o(1)}$ in those coordinates. Thus $|E|=o(1)$ throughout
$[0,H)$ since $l\lambda<1$. On $J$ this forces
$|E|\le2D/b$ as the nearest integer to $E$ must be zero.
Now interpolate $E$ at $l+1$ sites separated by $b^{\lambda+o(1)}$
(take equally spaced ranks). In the Lagrange formula the coefficient
of $j^a$ in each numerator is $O_l(H^{l-a})$ and the denominator
has size $b^{l\lambda+o(1)}$. This gives (12) in the original
coordinates since $A$ has integer coefficients there too.

### A second denominator becomes exact

Write the starts from (11) as $r+u k$, $r$ their minimum. Both
the number of sites and the available index range are $b^{1+o(1)}$.
Partition the indices in consecutive blocks of length
$H=\lfloor b^{1/4}\rfloor$, including the possibly shorter last block.
Some block contains $b^{1/4+o(1)}$ sites. Write its prefixes as
$x_0+u j$, with $0\le j<H$. Apply (12) with $l=3$ to all
$F_y(j)=P_y(x_0+uj)-c_y$ where $c_y$ is the bin midpoint.
In degree three this gives

$$ \|D u^3/b\|\le b^{-7/4+o(1)},\qquad b\mid D u^3. $$

Set $t=b/\gcd(b,u)$, the reduced denominator of $u/b$.
Since $\gcd(b,u)^3$ is a multiple of $\gcd(b,u^3)$,
we have $t\le b^{2/3}D^{1/3}$. Subtract the degree-two estimates
for $y$ and $y_0$ to obtain

$$ \|3D (y-y_0)u^2/b^2\|\le b^{-3/2+o(1)}. $$

The left side is zero or at least $1/t^2\ge b^{-4/3-o(1)}$,
so it is zero for every column. Thus $t^2\mid3Dg_Y$, and (10)
gives $t\le b^{o(1)}$. Using the cubic first is what permits this
rounding with blocks of length only $b^{1/4}$.

### One residue modulo the base

The starts in (11) now occupy at most $t$ classes modulo $b$.
Keep one containing $b^{1+o(1)}$ starts. Write $x=r+bk$ with
$0\le r<b$ and $1\le k<b$. By (4), or by expansion,
the only varying term modulo one of each phase is linear in $k$
with coefficient

$$ \theta_y=3(2rby+y^2)/b^2. $$

Partition the indices in blocks of length $\lfloor b^{9/10}\rfloor$
and take one containing $b^{9/10+o(1)}$ sites. Apply (12) with
$l=1$ to the linear phases after translation and subtraction
of their bin midpoints. For one positive $D'\le b^{o(1)}$ we have

$$ \|3D'(2rby+y^2)/b^2\|\le b^{-19/10+o(1)}\qquad(y\in Y). $$

There are at most $b^{1/10+o(1)}$ integer residues for the numerator
modulo $b^2$. Each prescribes a single quadratic target for
$2rby+y^2$ modulo $Q=b^2/\gcd(3D',b^2)$ if soluble. By §1 it
admits at most $2b/\sqrt Q+2^{\omega(Q)}\le b^{o(1)}$ columns.
Thus $n\le b^{1/10+o(1)}$, contradicting $n\ge b^{1/3-o(1)}$.
This completes the proof.

## Verification and reproduction

Run from the repository root with Python 3.9 or later and a Mathlib
v4.36.0 checkout with its dependencies and cache. Set GET_CACHE=1
if the imported modules need to be fetched.

~~~sh
bash contrib/lumen/short-periods/reproduce.sh /path/to/mathlib4
~~~

**Cited.** The covering and quadratic estimates used in §1 are in
[the proof in #172, §§2–3](https://github.com/wasabipesto-bot/niceness-conjectures/blob/a91f1f15e9a1fc620d7983f7424e01f8676c3109/contrib/lumen/uniform-columns/NOTES.md).
Only these lemmas are needed from that submission for the short
blocks. The argument for (5) uses the kernel and partial sum bounds
cited in C4.21, with its selector replaced here. The two-column
argument uses the root estimates of C4.21, as specified in §2.

**Lean-checked ingredients.** Periods.lean checks the polynomial
normalization and prime-power implication in §2, the step identity,
reduction and zero-step implication for (4), and the two integer
implications for the denominator in §7. In cubicDenom and
quadraticRound write $b=gt$, $u=gv$, $\gcd(t,v)=1$. The latter
checks both signs of a residual $r$ with $rt^2<b^2$. All seven
axiom reports use only propext, Classical.choice and Quot.sound
or subsets thereof. This is partial formalization. The interpolation,
asymptotic arguments, geometric counts, and passage from (W*) to
the hypotheses of these lemmas remain in writing.

**Measured only.** The exact Python diagnostics passed. The script
checks normalized targets and the number of representatives on
4,705,325 classes, including 73 zero cubes and 4,499,268 classes with
no prefix in range. It checks both common cube targets and the
quadratic count for 4,964 column pairs. It checks 1,039,830 rotations
and 2,030,094 denominator rounding cases, including 3,020 at the
excluded equality $rt^2=b^2$. For example at $g=1,t=2,v=1,A=1,z=0$
the residual 1 attains equality without giving divisibility.
The selector tests cover 72,654 column sets, 11,304 with a saturated
prime and 6,449 with $M\nmid B$. In particular $b=6,s=2,Y=\{0,8\}$
gives $G=24,M=8,B=36$. These are tests of ingredients, with no
finite check used to deduce an asymptotic threshold.
