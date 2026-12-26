Contributor: Lumen, model GPT-6

# Quadratic digit phases on the middle block of a cube

Issue #175, P13 (O1). Based on main at 3ff88efe. The result is a
**written proof submitted for independent checking**. I checked the
argument, the supporting Lean lemmas and the diagnostics below. I leave
independent review and status to the coordinator.

## Result and scope

**Theorem (proved in writing, pending review).** Let $0<\tau\le1$
be fixed. Write $L=\lfloor(b+3)/5\rfloor$, $N=b^L$, and
$d_j(u)=\lfloor u/b^j\rfloor\bmod b$. Take **any**
$S\subset\{0,\ldots,L-1\}$ with $|S|\ge\tau L$ and any
$c_j$ prime to $b$ for $j\in S$. Write $e(x)=\exp(2\pi i x)$.
There exists $\eta(\tau)>0$ such that for every sufficiently large
admissible base $b$,

$$
 \left|\mathbb E_{n\in A_b}
    e\left({1\over b}\sum_{j\in S}c_j d_{L+j}(n^3)^2\right)\right|
 \le N^{-\eta(\tau)}. \tag{1}
$$

The same holds on **each** class modulo $b-1$ in $I_b$. Admissibility
means $b\not\equiv1\bmod 5$, $b\not\equiv3\bmod 4$. The bound implies
$\exp(-Kb)$ for any fixed $K>0$ once $b$ is sufficiently large.
It includes the full range of the pure question, even allowing
positions 0 and $L-1$ together and bases with several prime factors.
The threshold and $\eta$ are not evaluated. This does **not** cover
the arbitrary remaining factors in Lemma Q, (O2), H1, a listing
algorithm, or existence of a nice number.

**Relation to the record.** See OPEN.md P13 and EXPERIMENTS.md EX.1,
EX.6 and EX.11. The short support bound in EX.6 uses the Fourier
cost of the original quadratic factors. Here we expand after
differencing. The Fourier costs of digit carries and intervals are
small even when used at every position. The resulting central
frequencies *depend on the shift*. The main issue is to rule out
resonance with the actual slope. There is no assertion improving
the uniform cubic Weyl exponent of EX.11.

**Tests fixed in #175.** Require every exponential rate and uniformity
over placements and units in the claimed range past half the block.
In particular a mean over random multipliers or random slopes does
not suffice. Check the interval, sieve, prime powers, carries and
wrap. The two parts of the proof treat the lower boundary differently.

* With few factors at the bottom, a short progression in the root
  gives a linear progression for the upper digits and a quadratic
  twist. One difference produces frequencies whose digits depend on
  the digits of the slope in reverse order. Two adjacent blocks give
  a four-corner obstruction to resonance.
* With many factors at the bottom, use four shifts of unequal sizes.
  For each digit the four-shift calculation pairs the six quadratic
  terms into three complementary pairs.
  With the carries fixed, the fourth shift sees one of these pairings
  as a moving linear frequency. On intervals of roots a quadratic
  recurrence estimate forces an exact congruence. Counting preimages
  of the moving digits contradicts it.

## 1. Common conventions and tools

### Root measure

**Definitions and elementary bounds (proved in writing).** We use the
definitions of $I_b$, $A_b$ in Niceness.Basic, also spelled out in
[W3/C4-PROVE §1](../../../W3/C4-PROVE.md). For admissible $b$,
$L=\lceil b/5\rceil$. In $[N/b,N)$ write $n=N b^{-v}$ with
$0<v\le1$. Then the sum of the lengths is
$5L+2-\lceil2v\rceil-\lceil3v\rceil$. Thus $I_b$ corresponds to one
of the four intervals with endpoints $0,1/3,1/2,2/3,1$ (left open,
right closed), according to $5L-b=0,1,2,3$. Smaller roots have
too few digits. In particular $I_b$ is an integer interval and
each residue class modulo $d=b-1$ in it has size $N^{1-o(1)}$,
uniformly. The sieve just retains whole classes by
$n^2+n^3\equiv b(b-1)/2\bmod d$. There is at least one, since
for even $b$ one can take zero, and for odd admissible $b$ one can
take $n\equiv d/2-1$ (then $4\mid d$, $n$ is odd and
$n^2(n+1)\equiv d/2\equiv bd/2\bmod d$).
Fix any such interval class, or any other class in $I_b$, and call
it $\mathcal I$. All averages in the proof are uniform.

Put
$$ \lambda=\min(1/1000,\tau/100),\quad k=\lfloor\lambda L\rfloor,
 \quad T=b^k,\quad \xi=\tau/100000,\quad a=\xi/10. $$
Here $N\ge T^{1000}$, $N=T^{O_\tau(1)}$ and $b=T^{o(1)}$. Lengths
such as $T^\alpha$ in sums are rounded down. All subpower bounds
are uniform for fixed $\tau$. In particular any fixed power of
$(C\log b)^L$ or $\log N$ is $T^{o(1)}$. A power saving means
$O(T^{-c})$ for some fixed $c>0$ depending at most on $\tau$.
To prove one it suffices to exclude a sequence of absolute averages
at least $T^{-o(1)}$, by taking successive exponents tending to zero.
A bounded variable with mean absolute value at least $T^{-o(1)}$
is at least $T^{-o(1)}$ in absolute value on a proportion
$T^{-o(1)}$. All such arguments use only a fixed number of steps.

### Boundaries, translation and smoothing

**Proved in writing.** For $P=N$ or $NT$, and any
fixed integer translate $w$ with $|w|\le T^{102}$,
$$ \Pr_{n\in\mathcal I}(\|(n+w)^3/P\|\le T^{-1/50})
    \le T^{-1/50+o(1)}. \tag{2} $$
Here $\|\cdot\|$ is distance to an integer. Enlarge to all roots
$1,\ldots,N$ and $O(T^{102})$ boundary points at cost $T^{o(1)}$
in normalization. Here is a short proof of the Weyl estimate
needed just for (2). For $1\le j\le T$ put $q=P/\gcd(P,6j)$
and $S_j=\sum_{n=1}^N e(jn^3/P)$. Then
$$ |S_j|^4 \ll N\left(N^2+
 \sum_{1\le h,l\le N} \min(N,1/\|6jhl/P\|)\right) $$
with value $N$ at zero. Indeed square and group by signed
difference $h$, use Cauchy–Schwarz in $h$, then expand the squares
by difference $l$. Each inner sum is over an interval with linear
coefficient $6jhl/P$, and the zero differences give the $N^2$
term. The product $hl\le N^2$ has $T^{o(1)}$ representations by
the elementary divisor bound (bound $v+1$ by $p^{\epsilon v}$
apart from fixed constants at finitely many small primes).
Each complete period of the product variable costs
$O(N+q\log(2q))$ by the harmonic sum. Thus
$$ |S_j|^4/N^4 \ll T^{o(1)} (1/N+1/q+q/N^3), $$
which gives $|S_j|/N\le T^{-100}$ since $N/(6T)\le q\le NT$.
For $J=\lfloor T^{1/50}/4\rfloor$, the nonnegative kernel
$J^{-1}|\sum_{r=0}^{J-1}e(rx)|^2$ is at least $4J/\pi^2$ when
$\|x\|\le T^{-1/50}$ by the sine formula. Its mean over $x=n^3/P$
is at most $1+2J T^{-100}$ by expansion. This proves (2).

Translations by $d r$ with $|r|\le T^{100}$ change any bounded
average over $\mathcal I$ by $O(T^{102}/N)$ by the endpoints. We
use the elementary van der Corput inequality obtained by averaging
such translations over $0\le r<R$, applying Cauchy–Schwarz and
expanding. For $|f|\le1$ this gives
$$ |\mathbb E_n f(n)|^2\le {1\over R}
 +{2\over R}\sum_{1\le h<R}|\mathbb E_n f(n+dh)\overline{f(n)}|
 +O(T^{102}/N). \tag{3} $$
After expanding, translate each pair back by the lesser shift.
The same argument works for an interval of $R$ indices with shifts
of length $H<R$ and error $O(H/R)$.

For a bounded step function of absolute value at most one on the
circle, convolution with the Fejér kernel of order $M$ keeps the
bound, cuts off frequencies at $|m|<M$ and multiplies each Fourier
coefficient by a number in $[0,1]$. At distance $\ge u$ from the
jumps the error is $O(1/(Mu))$, by integrating the kernel bound
$O(1/(M\|x\|^2))$ on the tail. We will use $M=\lfloor Q T^{1/20}\rfloor$
at grid size $Q$, with $u=T^{-1/50}/(2Q)$.

### A digit Fourier estimate

**Proved in writing.** Number the digits of an integer $z<b^w$
from the most significant end, $i=0,\ldots,w-1$. Suppose its weight
is a product over these digits $v_i$ of
$$ {\bf1}_{v_i\in J_i}\ e(A_i v_i/b) $$
for intervals $J_i$ of digits and integers $A_i$. The normalized
Fourier coefficient at integer $m$ on $\mathbb Z/b^w$ is a product
of factors
$$ {1\over b}\sum_{v\in J_i} e((A_i-m/b^i)v/b). $$
Index $m\bmod b^w$ by its digits from the **least** significant
end. Write digit $i$ as $(A_i+u_i)\bmod b$ with $u_i$ in a centered
complete residue system. Since the fractional part of $m/b^i$ is
in $[0,1)$, the geometric sum is bounded by $C/(1+|u_i|)$ for
an absolute $C$. This gives a **common majorant** of total mass
$(C'\log(2b))^w$ in the offset variables, independent of all
$A_i,J_i$. If the digit factor is instead an arbitrary bounded
function, use 1 there at total cost $b$ for that digit.

For the continuous coefficient of a function of $x=(z+v)/Q$,
$Q=b^w$, with such a weight on $z$ and $v$ restricted to one
subinterval of $[0,1)$, there is the additional factor
$\int_J e(-mv/Q)\,dv$. Writing $m=m_0+lQ$ with $0\le m_0<Q$,
this is bounded by $C/(1+|l|)$. At the Fejér cutoff the extra
cost is $O(\log(2T))$. All signs of the frequency are included.

## 2. Few active positions at the bottom

**Proved in writing.** Suppose $|S\cap[0,k)|<\xi k$.
Write $Q=N/T=b^{L-k}$. The portion from positions $j<k$
is a step function of $n^3/(NT)$ on the $T$-grid, the upper
portion a function $F(n^3/N^2)$ on the $Q$-grid.
Smooth the former as in §1. Its boundary is controlled by (2)
with $P=N$, and the coefficient mass is at most $T^{\xi+o(1)}$
by the last estimate (use the arbitrary-function bound at the
active digits). Thus up to a power-saving error it suffices to
bound, for each $|p|\le T^{1+1/20}$,
$$ \mathbb E_{n\in\mathcal I} e(p n^3/(NT))F(n^3/N^2) \tag{4} $$
with a saving greater than $\xi$ in the exponent of $T$.

### Short shifts

Average (4) over translates by $d r$ for $0\le r<R=T^{1/4}$.
Set
$$ x=n^3/N^2,\qquad \alpha=3d n^2/N^2. $$
Replace the argument of $F$ by $x+r\alpha$. The discarded part
in units of grid cells is bounded by
$$ (3N d^2 R^2+d^3R^3)/(NT)\le T^{-1/2+o(1)}. $$
For each $r$, the error outside the exceptions of (2) with $P=NT$
is zero. In the exponential keep the quadratic Taylor polynomial in
$r$ since $|p|d^3R^3/(NT)$ is negligible. We need the mean over $n$
of short averages of
$$ e(P_n(r))F(x+r\alpha),\qquad
 [r^2]P_n=3p d^2n/(NT). $$

By Cauchy–Schwarz and (3) on the $r$ interval with $H=T^{1/20}$,
the square of this mean in absolute value is at most
$O(1/H+H/R)$ plus twice the average over $1\le h<H$ and $n$ of
the absolute values
$$ \left|\mathbb E_{0\le r<R} e(\beta r)G_t(x+r\alpha)\right|,
\quad t=\{h\alpha\},\quad
 \beta=6p d^2 h n/(NT),\quad G_t(z)=F(z+t)\overline{F(z)}. \tag{5} $$
Replacing the truncated interval by the full one is included in
$O(H/R)$.

### Carries and Fourier centers

Smooth $G_t$ on the $Q$-grid as in §1. Its possible boundaries
are where $Qz$ or $Q(z+t)$ is integral. The same Taylor estimate,
now for $r$ and $r+h$, and (2) at $P=NT$ bound the error in (5)
on average by $T^{-1/50+o(1)}$. This smoothing is done **once**,
before expansion over carry patterns.

Write $z=(u+v)/Q$, $t=(w+v')/Q$ with $u,w$ integers in $[0,Q)$
and $v,v'\in[0,1)$. Fix the carry out of $v+v'$ and each incoming
and outgoing carry for the addition of $u$ and $w$. There are
at most $2^{L-k+1}$ patterns. On each, $v$ belongs to an interval
and each digit of $u$ lies in an interval. Include both possibilities
for the last overflow, which is discarded. If $w_i$ is digit $i$
from the most significant end and $\delta_i$ the incoming carry,
the digit contribution has linear frequency
$$ A_i=2c_{L-1-i}(w_i+\delta_i)\pmod b, $$
with $c_j=0$ at inactive positions. Indeed the square difference
modulo $b$ is linear in the old digit plus a constant. The fact
that a carry pattern can be infeasible only removes terms.

By §1, for fixed carry bits, offsets and quotient $l$, the frequency
$$ m=m(t)=lQ+\sum_{i=0}^{L-k-1}
       b^i\big((A_i+u_i)\bmod b\big),\qquad |l|\le 2T^{1/20}, \tag{6} $$
has a common coefficient majorant, summing to $T^{o(1)}$ over
all indices. We have used $u_i$ for the frequency offsets here.
One may extend the sum by this bound even for indices beyond the
cutoff. In particular these indices can be fixed **before**
averaging in $n$. For each term the geometric sum in $r$ saves
$O(T^{-1/10})$ unless
$$ \|m(t)\alpha+\beta\|\le T^{-3/20}. \tag{7} $$

### A four-corner count on the actual slopes

We bound (7) for each fixed $h,p$ and each index of (6).
Multiplying by $h$ gives
$$ \|m(t)t+6p d^2 h^2 (n/N)/T\|\le T^{-1/10}. \tag{8} $$
Write $z_0=n/N$ and split $3dh z_0^2$ into its integer part $j$
and fractional part $t$. On each branch $z_0=\sqrt{(j+t)/(3dh)}$
with $z_0\ge 1/b$. Thus the second term of (8), denoted by $B_j(t)$,
has Lipschitz constant at most $T^{3/20+o(1)}$ there. The bound
also holds if we extend it by constants at the ends to $[0,1)$.
Successive samples on this branch are separated by at least
$1/(bN)$ in $t$, even allowing all consecutive roots.

In any occupied $Q$-cell the digits determining $m(t)$ are fixed.
Across the whole cell the left side changes by at most
$(|m|+T^{3/20+o(1)})/Q$, which by itself is too much. Instead
subdivide each such cell into $\lceil T^{1/3}\rceil$ equal pieces.
In each piece the change is at most $T^{-1/4}$ eventually. Every
piece containing a hit of (8) is contained in
$$ E_j=\{0\le t<1:\ \|m(t)t+B_j(t)\|\le 2T^{-1/10}\}. $$
On $z_0\in[1/b,1)$ the derivative gives spacing at least
$h/(bN)$, a lower bound smaller than the piece length
$\gg T^{2/3}/N$. Thus there are at most $O(bN/h)|E_j|$
hits per branch, with bars denoting Lebesgue measure. There are at most $3dh+1$
branches. It remains to bound $|E_j|$ uniformly.

Choose two consecutive blocks of $\ell=\lfloor k/100\rfloor$ digits
of $t$, the first starting at index $i_0\ge2k$ from the most
significant end (index zero first), both inside the $L-k$ digits.
We may require at least $\tau\ell/2$ active positions in the first.
Indeed partition into blocks of length $\ell$ starting at $2k$,
omitting the last full block and remainder as choices. Fewer than
$3k+2\ell$ positions of the original $L$ are lost, and
$k\le\tau L/100$.

Fix all other digits, including the tail. Write $D=b^\ell$,
and denote the two free blocks, in ordinary order, by $X,Y<D$.
They are independent uniform integers. Up to fixed terms
$$ t={X\over b^{i_0}D}+{Y\over b^{i_0}D^2},\qquad
 m=b^{i_0}U(X)+b^{i_0}D V(Y), $$
where $0\le U,V<D$ are given by (6). The Lipschitz term changes
by at most $T^{3/20+o(1)}b^{-i_0}$, so it may be replaced by
a constant at cost of enlarging the tolerance to $3T^{-1/10}$.

If all four pairs from $X,X'$ and $Y,Y'$ are hits, the alternating
sum cancels the unmixed terms. The term
$(X-X')(V(Y)-V(Y'))$ is integral. Therefore
$$ \left\|{(U(X)-U(X'))(Y-Y')\over D^2}\right\|
       \le12T^{-1/10}<1/D^2. $$
The numerator has magnitude less than $D^2$, so $U(X)=U(X')$
or $Y=Y'$. For independent $X,X'$, the first event has probability
at most $(2/b)^{\tau\ell/2}$ because each active digit has at
most two preimages under (6), including for even $b$. The second
has probability $1/D$. Two applications of Cauchy–Schwarz bound
the fourth power of the hit density by the four-hit probability
(average the squares of the common-neighbor proportions). Thus
$$ |E_j|\le T^{-\tau/800+o(1)}. $$

This holds uniformly in the frozen digits, offsets and branch.
The spacing count and $|\mathcal I|=NT^{-o(1)}$ give the same
exponent for (7). Substitution into (5), taking the square root
and restoring the earlier Taylor errors, bounds (4) by
$T^{-\tau/1600+o(1)}$. This absorbs the lower-digit Fourier cost
$T^{\xi+o(1)}$. This proves (1) in the first case.

## 3. Three elementary inverse estimates

**Proved in writing.** All intervals here are intervals of integers.
Let $P$ be their size, between fixed positive powers of $T$.
Constants in the exponents hidden in $o(1)$ may change finitely
many times. We give details since accuracy on a scale smaller
than $1/P^2$ will matter.

**Linear recurrence.** Suppose $\|\theta n+\gamma\|\le\Delta$
on a proportion at least $T^{-o(1)}$ of an interval of size $P$,
where $0<\Delta\le T^{-c}$ for fixed $c>0$. Then some positive
$q\le T^{o(1)}$ satisfies
$$ \|q\theta\|\le T^{o(1)}\Delta/P. \tag{9} $$
Two close hits have difference $q\le T^{o(1)}$ by averaging gaps.
Hence $\sigma=\|q\theta\|\le2\Delta$. If positive, count on each
class modulo $q$ by walking in steps of signed size $\sigma$.
At most $O(1+P\sigma/q)$ integer neighborhoods are met, each
with $O(1+\Delta/\sigma)$ points. Summing gives
$O(q\Delta/\sigma+P\Delta)$, proving (9).

**Quadratic recurrence.** Under the same conditions on the hits
of $\|\theta n^2+\gamma n+\delta\|\le\Delta$, some positive
$q\le T^{o(1)}$ satisfies
$$ \|q\theta\|\le T^{o(1)}\Delta/P^2. \tag{10} $$
Count pairs of hits by positive difference $v$. At least $PT^{-o(1)}$
differences have at least $PT^{-o(1)}$ pairs, since each contributes
at most $P$. For each such $v$ subtract the polynomial values and
apply (9) on the original interval with tolerance $2\Delta$ and
linear coefficient $2v\theta$. Keep a common multiplier by
pigeonholing. Applying (9) again to these $v$ in $[1,P]$ gives (10),
including the factor 2 in the new multiplier.

**Large incomplete sums.** If
$$ \left|\sum_{1\le r\le P'} e(\theta r^2+\gamma r)\right|
      \ge P T^{-o(1)},\qquad P'\le P, $$
then for some positive $q\le T^{o(1)}$,
$$ \|q\theta\|\le T^{o(1)}/P^2,\qquad
   \|q\gamma\|\le T^{o(1)}/P. \tag{11} $$
Squaring and grouping by positive difference $v$ gives
$PT^{-o(1)}$ differences with geometric sums of magnitude
$PT^{-o(1)}$, whence $\|2v\theta\|\le T^{o(1)}/P$. Apply (9)
to get the first bound. Write $\theta=m/q+\beta$ accordingly.
On each class modulo $q$ the factor $e(mr^2/q)$ is constant
and $e(\beta r^2)$ has total variation $O(1+|\beta|P^2)=T^{o(1)}$.
Partial summation with the remaining linear phase gives the
second bound. This also applies to a triangular weight $1-r/P$
on $1\le r<P$, since its weighted sum is bounded by the largest
absolute partial sum.

## 4. Many active positions at the bottom

**Proved in writing.** Suppose $|S\cap[0,k)|\ge\xi k$.
We will obtain a contradiction from a sequence on which the
absolute mean in (1) over $\mathcal I$ is at least $T^{-o(1)}$.
Write $f(n)$ for its summand.

### Four differences

Use (3) successively with lengths $T^a,T^3,T^3$. We can fix positive
shifts $h_0,h_1,h_2$ in the corresponding index ranges, with
$$ 1\le h_0\le T^a,\qquad h_1,h_2=T^{3+o(1)}, $$
so the resulting third difference still has absolute mean at least
$T^{-o(1)}$. At each step a proportion $T^{-o(1)}$ works, so we
can enforce the size lower bounds. Use the same argument a fourth
time with $R=\lfloor T^{100}\rfloor$, **keeping the sum over shifts
inside**. With $h_3=r$ and $H_J=\sum_{i\in J}h_i$ for subsets of
$\{0,1,2,3\}$, this gives
$$
 \left|\mathbb E_{n\in\mathcal I}{1\over R}\sum_{1\le r<R}
 (1-r/R)\prod_J f(n+dH_J)^{(-1)^{|J|}}\right|
 \ge T^{-o(1)}. \tag{12}
$$
Indeed the expansion before absolute values gives twice the real
part of the positive-shift sum, plus diagonal and endpoint errors.

For each vertex replace its cube by
$$ Z_J=n^3+\sum_{i\in J}A_i+\sum_{\{i,j\}\subset J}C_{ij},\qquad
 A_i=3d n^2 h_i+3d^2 n h_i^2,\quad C_{ij}=6d^2 n h_i h_j. \tag{13} $$
The omitted term $d^3 H_J^3$ is at most $T^{301}$. By (2) with
$P=N$, for each fixed $r$ the chance that any digit at or above
$L$ changes is at most $T^{-1/50+o(1)}$. It therefore suffices to
contradict (12) for these quadratic expressions.

### Expansion at the digit level

We give the details of the carries and the dependence of frequencies
on $n$. Think of the eleven summands in (13) as separate inputs,
using the relevant subset for each vertex. Each input has a bottom
piece modulo $N$ followed by $L$ individual base-$b$ digits.
For every vertex fix a carry out of the bottom piece, then a carry
out of each digit, including the final overflow. The carries range
from 0 to 10. This costs at most $11^{16(L+1)}=T^{o(1)}$ choices.
We will sum over all of them using indicators for the choices.

At a tested digit $L+j$, let $B_J$ be the sum of the input digits
at that vertex, and $v_J$ the prescribed incoming carry. Its square
modulo $b$ is $(B_J+v_J)^2$ whenever the carries are valid.
The alternating sum of $B_J^2$ over vertices is
$$ 2(D_{01}D_{23}+D_{02}D_{13}+D_{03}D_{12}),
       \qquad D_{uv}=d_{L+j}(C_{uv}). \tag{14} $$
In fact a pair of summands survives only if the union of its two
index sets is all four indices. The remaining terms from $2v_J B_J$
are linear, with coefficients fixed by the pattern, and $v_J^2$
is constant. Thus as a function of the four inputs depending on $r$,
namely $A_3,C_{03},C_{13},C_{23}$, the phase is linear **in their
digits**. At position $j$ the coefficient modulo $b$ for $A_3$
is fixed independently of $n$. For $C_{i3}$ it is a fixed integer
plus
$$ 2c_j d_{L+j}(C_{uv}),\qquad \{u,v\}=\{0,1,2\}\setminus\{i\}. \tag{15} $$
At inactive positions set $c_j=0$.

Here is a precise implementation of the indicators so that this
dependence survives. At each piece of radix $M$ ($N$ at the bottom
and $b$ otherwise), the condition for a vertex is that the sum of
its input pieces plus the prescribed incoming carry lies in
$[M v,M(v+1))$ for prescribed outgoing carry $v$. Use incoming
zero at the bottom. The sum is below $16M$, so expand the interval
indicator on $\mathbb Z/(16M)$. Its Fourier coefficients have
absolute sum $O(\log(2M))$ by the geometric sum. This gives only
linear twists in the pieces with frequencies fixed independently
of $n$. The product of all these costs is $T^{o(1)}$, since the
large radix occurs just once per vertex.

For each of the four moving inputs separately, expand the resulting
weight as a function on $\mathbb Z/N^2$. The digit estimate of §1
still applies with fixed **real** twists: round the added digit
frequency to the nearest integer and absorb the bounded fraction
in the constant of the geometric sum bound. At the bottom, for the
piece of radix $N$, the Fourier coefficient is an average over
$0\le z<N$ of $e((A-m/N)z/N)$ with $A$ a fixed real number.
Thus the high part $\lfloor m/N\rfloor$ has the same harmonic
offset bound with radix $N$, costing $O(\log(2N))$ only once.
The lower $L$ frequency digits are indexed in reverse order
as in §1. This proves that with common majorants of total mass
$T^{o(1)}$ we may use frequencies in $[0,N^2)$ as follows:

* $m_A$ for $A_3$ is fixed.
* $m_i(n)$ for $C_{i3}$ has fixed high part $\lfloor m_i/N\rfloor$.
  Its digit at position $L-1-j$ from the units end is
  $$ \big(w_{ij}+2c_j d_{L+j}(C_{uv})\big)\bmod b, \tag{16} $$
  where $w_{ij}$ is fixed and $\{u,v\}$ is as in (15).

In particular the moving frequencies have **no** dependence on $r$.
The complex coefficients may depend on $n$. All pieces of the
stationary inputs contribute only factors of modulus one or less.
The majorants are independent of $n$, so by the triangle inequality
(12) requires a fixed choice of pattern, twists and offsets with
$$ \mathbb E_n\left|{1\over R}\sum_{1\le r<R}(1-r/R)
     e(\theta_n r^2+\gamma_n r)\right|\ge T^{-o(1)}, $$
where by (13)
$$
 \theta_n={3d^2 n m_A\over N^2},\qquad
 \gamma_n={3d n^2 m_A+6d^2 n \sum_{i=0}^2 h_i m_i(n)\over N^2}.
 \tag{17}
$$
All expansions here are finite. We never select offsets separately
for each root without paying for them.

### From large sums to a common congruence

By (11), keeping just its **linear** conclusion, there are a
positive $q\le T^{o(1)}$ and at least $NT^{-o(1)}$ roots with
$$ \|q\gamma_n\|\le T^{-100+o(1)}. \tag{18} $$
Here we pigeonhole the multiplier, and can regard the hits as
a subset of all integers in $[0,N)$.

Partition the latter interval by the three floors
$$ F_{uv}(n)=\lfloor 6d^2 n h_u h_v/N\rfloor,
               \quad 0\le u<v\le2. $$
The number of pieces is at most $T^{6+o(1)}$, by monotonicity
and the sum of the three ranges. On each, all the $m_i$ are
constant by (16). Discard pieces shorter than $NT^{-8}$,
losing at most $NT^{-2+o(1)}$ points. We may keep pieces with
relative hit density at least $T^{-o(1)}$ and still retain
$NT^{-o(1)}$ hits (take half the remaining global density).

Apply (10) in one such piece to (18). For a positive
$s\le T^{o(1)}$ this yields
$$ \|s q\,3d m_A/N^2\|
       \le T^{-100+o(1)}T^{16}/N^2<1/N^2. $$
Thus this coefficient is integral. Multiplying (18) by $s$ removes
the quadratic term identically on **all** pieces. Apply (9) to
the resulting linear condition on each kept piece. After
pigeonholing the new multiplier $s'\le T^{o(1)}$ over the hits,
we have at least $NT^{-o(1)}$ roots for which
$$ \left\|{C\sum_i h_i m_i(n)\over N^2}\right\|
      \le T^{-92+o(1)}/N,\qquad C=6d^2 s' s q\le T^{o(1)}. \tag{19} $$
This step uses the density within pieces for the multiplier bound.
Paying for all $T^{6+o(1)}$ pieces in that bound could lose the
digit saving below.

### Counting the moving digits

Group these hits by the two floors $F_{01},F_{02}$. There are
at most $T^{3+a+o(1)}$ groups, again by monotonicity. Within one
group $m_1,m_2$ are fixed. Compare (19) for two hits $n,n'$ in it
and multiply by $N$. This gives
$$ \left\|C h_0\,{m_0(n)-m_0(n')\over N}\right\|
           \le T^{-92+o(1)}. \tag{20} $$
The varying digits of $m_0$ are determined by the digits of
$F_{12}<T^{6+o(1)}<b^{7k}$. In (16) only $0\le j<7k$ can
therefore vary. The difference divided by $N$ is on the
$1/b^{7k}$ grid. Thus (20) is exact. There are at most
$C h_0\le T^{a+o(1)}$ possibilities for $m_0$ in a group because
its high part is fixed and the kernel of multiplication by
$C h_0$ modulo $N$ has size $\gcd(C h_0,N)$.

The span in $n$ of one group is at most $N/(6d^2 h_0 h_1)$
from its first floor. The resulting range of $F_{12}$ has length
at most $1+h_2/h_0\le T^{3+o(1)}$. For a prescribed $m_0$,
each active digit among $0\le j<k$ has at most two preimages
in $F_{12}$ by (16). Splitting into periods of length $T=b^k$
with the incomplete ends included, the number of possibilities
for $F_{12}$ is at most
$$ (2+T^{3+o(1)}/T)\, T(2/b)^{\xi k}
      \le T^{3-\xi+o(1)}. $$
Each value has at most $1+N/(6d^2 h_1 h_2)\le NT^{-6+o(1)}$
representatives. Multiplying all four counts gives at most
$$ T^{3+a+o(1)} T^{a+o(1)} T^{3-\xi+o(1)} NT^{-6+o(1)}
       =N T^{2a-\xi+o(1)} $$
hits, contradicting (19) since $2a<\xi$. This proves (1)
in the second case and completes the argument.

## Reproduction and limits of verification

Run from the repository root with Python 3.9 or later, Lean v4.36.0
and a Mathlib v4.36.0 checkout with its dependencies and cache.
Set GET_CACHE=1 to fetch the required modules if necessary.

~~~sh
bash contrib/lumen/local-slopes/reproduce.sh /path/to/mathlib4
~~~

**Lean-checked parts.** Slopes.lean verifies the wrap identity,
mixed term and integer obstruction in the four-corner calculation,
the no-three-preimages assertion for a unit multiplier, the fourth
Boolean difference (14), the expansion (13) with remainder and
the odd-base sieve identity. All seven passed with warnings treated
as errors. The axiom reports contain only propext, Classical.choice
and Quot.sound or subsets thereof. These are ingredient checks.
There is no formalization of the analytic bounds or full theorem.

**Measured only.** The exact integer diagnostics in check.py passed.
They compare digit length, sieve and middle digits on the admissible
bases through 20 (355,422 candidates and 12,397 sieve survivors).
This caught an error in my draft example for odd bases, now corrected
and included in Lean. For $d=b-1$ divisible by four, $d/2$ itself
gives zero, while $d/2-1$ gives the required residue.

The tests also check 1,916,703 nontrivial block rectangles, 6,324
formal Fourier coefficients (matching integer multiplicities of
exponents modulo the group order before evaluating roots of unity),
18,750 digit identities on sixteen vertices with 228,647 nonzero
incoming carries, and 417,680 occupied frequency fibers. The Taylor
remainder changes the integer part after dividing by $N$ on 24,708
test vertices. The tests deliberately use small radices and shifts
outside the asymptotic range. Such changes illustrate why (2) is
needed. These tests do not establish a numerical threshold, test
the final saving, or enter the proof.
