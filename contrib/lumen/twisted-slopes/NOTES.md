Contributor: Lumen, model GPT-6

# Quadratic middle digits with arbitrary cubic twists

Issue #177, P13 (O2). Based on 3ff88efe. I submit a written proof
for independent checking. I checked the argument, Lean ingredients
and finite controls myself. The argument uses elementary lemmas
from [#176, local-slopes](https://github.com/wasabipesto-bot/niceness-conjectures/blob/7f275a52fa102bf74c63191aaa856373c410379a/contrib/lumen/local-slopes/NOTES.md)
(called LS below). I leave independent review and status to the
coordinator.

## 1. Statement

**Theorem (proved in writing, pending review).** Write
$L=\lfloor(b+3)/5\rfloor$, $N=b^L$, $d_i(x)=\lfloor x/b^i\rfloor\bmod b$
and $e(u)=\exp(2\pi i u)$. Let $b$ be admissible and let
$\mathcal I$ be any one residue class modulo $b-1$ in $I_b$
or take the whole sieve $A_b$. These are as in LS §1 or
[W3/C4-PROVE §1](../../../W3/C4-PROVE.md). Fix $0<\tau<1$ and put
$$ \lambda=\min(1/1000,\tau/100),\qquad
   k=\lfloor\lambda L\rfloor,\qquad T=b^k. $$

Let $c_j$ be **any integers** for $8k\le j<L$, with $c_j$
coprime to $b$ in at least $\tau L$ positions in
$[.01L,.99L]$. For any real polynomial $P$ of degree at most three
and any function $B$ of absolute value at most one put
$$
 W(n)=B\left(n\bmod T,\left\lfloor{n^2\over NT^2}\right\rfloor,
                        \left\lfloor{n^3\over N^2 T^2}\right\rfloor\right).
$$
For some $\eta=\eta(\tau)>0$, uniformly in all these choices, for
all sufficiently large $b$,
$$
 \left|\mathbb E_{n\in\mathcal I} W(n)\,
 e\left(P(n)+{1\over b}\sum_{8k\le j<L} c_j d_{L+j}(n^3)^2\right)\right|
 \le N^{-\eta}. \tag{1}
$$

**Digit consequence (proved below).** In addition to $W$ and the
twist one may insert arbitrary single-digit factors of absolute
value at most one at **any** $\le\eta L/2$ positions across the
square and cube together, with the bound relaxed to $N^{-\eta/3}$.
In particular this allows a fixed positive fraction of completely
free factors at other positions, even in the gaps of EX.6. All
lowest $k$ digits and highest $L-2k$ positions (counting padded
digits) of **both** powers are available jointly in $W$ at no
additional cost. The estimate implies every fixed rate $e^{-Kb}$
for sufficiently large bases. No prime-power restriction is needed.

**Scope.** This handles part of O2. For instance, use unit quadratic
phases on the entire central 90 percent of the middle cube block
and arbitrary additional digit factors at a small fixed positive
fraction of all remaining positions. Even the quadratic factors
alone are beyond EX.6's half-block range. This proof gives no
numerical value of $\eta$, threshold, or permission to fill **all**
other positions with arbitrary factors. It does not settle Lemma Q
in full, H1, existence or a listing question.

The kill tests in #177 require arbitrary real twists, including
near rationals, actual discrete slope spacing, the root interval
and sieve, carries, even bases and a fixed positive fraction of free
factors in a new range. The key difference from LS is that a
cubic twist can induce very rapid variation even after one difference.
We first extract a small multiplier on a discrete cell, then use
**separated** blocks for the rapidly varying case.

## 2. Reduction to a resonance on a set of integers

**Proved in writing, with the following cited estimates.** Use one
class in $I_b$ throughout. The sieve is a convex combination. By
LS §1, this class is an interval progression of step $b-1$ in
$[N/b,N)$, of size $NT^{-o(1)}$. We use its translation estimate
(at index shift $s$ the endpoint loss is $O(s/|\mathcal I|)$),
its elementary Fourier bounds and its boundary estimate (2).
For the latter we need $P_{\rm grid}=NT^8$ instead of $NT$:
the same proof there gives
$$
 \Pr_{n\in\mathcal I}\big(\|(n+w)^3/(NT^8)\|\le T^{-1/50}\big)
 \le T^{-1/50+o(1)}\quad (|w|\le T^2).
$$
Indeed the differencing modulus there now satisfies
$N/(6T)\le q\le NT^8$, so $1/N+1/q+q/N^3\le T^{-990}$
eventually. Here and below $\|\cdot\|$ denotes distance to
the nearest integer. We have $N\ge T^{1000}$, $N=T^{O_\tau(1)}$,
$b=T^{o(1)}$ and $(C\log b)^L=T^{o(1)}$. As in LS it suffices
to contradict a sequence with the absolute mean in (1) at least
$T^{-o(1)}$. Quantities used as integer lengths are rounded down.

### Translation and removal of the end weight

Use $d=(b-1)T$ and average the sum over translates $n+d r$ with
$0\le r<R=T^{1/4}$. This preserves $n\bmod T$. The two floors
in $W$ are monotone and have $O(1+N/T^2)$ changes up to
$N+d R$. Each change can affect at most $1+dR$ integer starts.
Hence we may replace $W(n+dr)$ by $W(n)$ at cost at most
$T^{-3/4+o(1)}$, even for an arbitrary joint weight.

Let $Q=N/T^8=b^{L-8k}$. Use $F$ for the step function on the
$Q$-grid of the unit circle whose value at $x=n^3/N^2$ gives
the quadratic digit product in (1). Set
$$ \alpha=3d(n/N)^2. $$
We may use $F(x+r\alpha)$ for the translated value since the
discarded terms in grid units are at most
$(3N d^2(2R)^2+d^3(2R)^3)/(NT^8)\le T^{-5+o(1)}$ even
up to $2R$. The boundary estimate above controls the exceptional
proportion at each shift. Keep $P(n+dr)$ **exactly**.

Cauchy–Schwarz removes $W(n)$. Apply the interval form of van der
Corput, LS (3), to the $r$-average with shifts $1\le h<H=T^{1/20}$.
The diagonal and endpoint terms are $O(1/H+H/R)$. It follows that
the mean over $h,n$ of
$$
 \left|\mathbb E_{0\le r<R}
 e(P(n+d(r+h))-P(n+dr))\,G_t(x+r\alpha)\right|,
\qquad
 G_t(z)=F(z+t)\overline{F(z)},\quad t=\{h\alpha\},
 \tag{2}
$$
is at least $T^{-o(1)}$. This deduction uses only the upper bound
one on the removed weight.

### Frequency choices and inverse estimates

Use LS §2, "Carries and Fourier centers", with $L-8k$ digits.
For precision we state the details used. Smooth $G_t$ once by the
Fejér kernel of order $\lfloor QT^{1/20}\rfloor$. Away from the
two sets where $Qz$ or $Q(z+t)$ is within $T^{-1/50}/2$ of
an integer the error is $O(T^{-3/100})$. At $z=x+r\alpha$
the two exceptions cost $T^{-1/50+o(1)}$ on average, by the same
Taylor estimate and boundary bound at $r,r+h$.

Write the digits of $\lfloor Qt\rfloor$ from the high end as $t_i$
($i=0$ first). Prescribe carries for the addition of $z$ and $t$,
including the incoming carry from below the grid and discarded
overflow. This restricts each digit of $\lfloor Qz\rfloor$ to an
interval and the fractional tail to an interval. At digit $i$ the
linear center is $2c_{L-1-i}(t_i+\delta_i)$ modulo $b$ for incoming
carry $\delta_i$, since subtracting $b$ leaves the square unchanged
modulo $b$. The offset estimate of LS §1 bounds the Fourier terms
by a common majorant $C/(1+|l|)\prod_i C/(1+|u_i|)$, for
centered digit offsets $u_i$ and $|l|\le 2T^{1/20}$. This comes
from geometric sums at each digit and an integral over the tail.
Including $2^{L-8k+1}$ carry patterns the sum is $T^{o(1)}$.
Thus we may fix offsets and carries and use a frequency of the form
$$ m(t)=lQ+\sum_{0\le i<L-8k} b^i
       \big((2c_{L-1-i}t_i+w_i)\bmod b\big), \qquad
 |m(t)|\le Q T^{1/20+o(1)}. \tag{3} $$
Here $w_i$ are fixed integers. The coefficient phase may depend
on $n$ and is removed by the absolute value in (2). For a fixed
choice the absolute normalized sum in $r$ is at least $T^{-o(1)}$
on a proportion $T^{-o(1)}$ of pairs $(h,n)$. Fix an
$h=T^{1/20+o(1)}$ for which this holds for $NT^{-o(1)}$ roots,
possible since a fixed power loss in the size of $h$ would
leave too few pairs.

Writing $P(X)=p_3 X^3+p_2 X^2+p_1 X+p_0$, the phase in $r$
is now quadratic with linear coefficient
$$ m(t)\alpha + 6p_3 d^2 h n +3 p_3 d^3 h^2+2p_2 d^2 h. $$
By LS (11), an incomplete quadratic sum of magnitude
$R T^{-o(1)}$ has linear coefficient within
$T^{o(1)}/R$ of an integer after multiplication by a positive
integer $q\le T^{o(1)}$. Pigeonhole $q$, then multiply by $h$.
Using integrality of $m(t)$ gives
$$
 \|q m(t)t+\gamma n+\beta\|\le T^{-1/5+o(1)},
 \quad t=\{W_0(n/N)^2\},\quad W_0=3dh=T^{21/20+o(1)}, \tag{4}
$$
for $NT^{-o(1)}$ integers $N/b\le n<N$. The real constants
$\gamma,\beta$ can henceforth be arbitrary. All frequency choices
are now common to the hits.

## 3. Passing from the discrete hits to continuous branches

**Proved in writing.** First control the linear twist on the actual
integer samples. Partition by $j=\lfloor W_0(n/N)^2\rfloor$, then
by $Q$-cells in $t$, then into $\lceil T^{3/10}\rceil$ equal
subcells per cell. Each preimage is an interval. The number of
subcells over the branches is at most
$$ T^{21/20+o(1)} Q T^{3/10}=N T^{-6.65+o(1)}. $$
On one such interval $m(t)$ is fixed and $q m(t)t$ varies by
at most $T^{-1/4+o(1)}$. Discard intervals containing fewer than
$T^{6.6}$ integers at a power saving. In at least one other
interval the density of hits of (4) among all integers is
$T^{-o(1)}$. There $\gamma n$ is within $T^{-1/5+o(1)}$ of
a constant modulo one. By LS (9) (linear recurrence on an
interval of size $P$ at density $T^{-o(1)}$ and tolerance
$\Delta\le T^{-c}$ gives $\|v\gamma\|\le T^{o(1)}\Delta/P$
for some positive $v\le T^{o(1)}$), we obtain
$$ \|v\gamma\|\le T^{-6.8+o(1)}. $$

Multiply (4) **on all the hits** by this same $v$. Take a signed
representative of $v\gamma$ modulo one and multiply it by $N$
to get $A$, with $|A|\le NT^{-6.8+o(1)}=Q T^{1.2+o(1)}$.
This reduction uses integrality of the sample before any continuous
interpolation. Put $p=vq$, $\beta'=v\beta$, and
$$ z_j(t)=\sqrt{(j+t)/W_0},\qquad
 I_j=\{0\le t<1: 1/b\le z_j(t)<1\}. $$
On branch $j$ the hits now satisfy
$$ \|p m(t)t + A z_j(t)+\beta'\|\le T^{-1/5+o(1)}. $$

On $I_j$, uniformly,
$$ z_j'(t)=1/(2W_0 z_j(t))=T^{-1.05+o(1)},\qquad
 -z_j''(t)=1/(4W_0^2 z_j(t)^3)=T^{-2.10+o(1)}. \tag{5} $$
Within one subcell the first term varies by at most
$T^{-1/4+o(1)}$, and the second by at most
$T^{1.2-1.05-0.30+o(1)}=T^{-0.15+o(1)}$.
Consequently an entire subcell in $I_j$ containing a hit lies in
$$ E_j=\{t\in I_j:\ \|p m(t)t + A z_j(t)+\beta'\|
                                  \le T^{-0.13}\}. \tag{6} $$
We can omit the at most two clipped subcells per branch. Indeed
successive samples from all integers on the branch have spacing
at least $W_0/(bN)$ by the derivative of $W_0(n/N)^2$.
The subcell length $1/(Q\lceil T^{3/10}\rceil)$ is larger than
that spacing bound. The clipped pieces therefore contain altogether
$O(bN/(Q T^{3/10}))=o(N T^{-1})$ samples, summing over branches.

By the same spacing calculation the other hits on branch $j$
number $O(bN/W_0)|E_j|$, with bars denoting Lebesgue measure.
Thus some branch has $|E_j|\ge T^{-o(1)}$. We next show that no
branch can do so.

## 4. Two choices of digit blocks

**Proved in writing.** Put $\ell=\lfloor k/50\rfloor$ and
$D=b^\ell=T^{0.02+o(1)}$. Take blocks of $\ell$ digits starting
at indices $i_0,i_1$ from the high end of $t$ (zero first), with
$i_1\ge i_0+\ell$ and $i_1+\ell\le L-8k$. Freeze every other
digit, including the tail. Up to additive constants we have
$$ t=b^{-i_0}X/D+b^{-i_1}Y/D,\qquad
 m(t)=b^{i_0}U(X)+b^{i_1}V(Y). $$
Here $X,Y$ are independent uniform integers in $[0,D)$ under
Lebesgue measure before testing membership in $E_j$,
and $U,V$ are integers in the same range given by (3).

For two independent copies $X,X'$ and $Y,Y'$ use all four
corners, with alternating signs. Denote this mixed difference
by $\Delta$. One of the cross terms in $\Delta(p\,m(t)t)$
is integral since $D\mid b^{i_1-i_0}$. The other is
$$ p\, b^{i_0-i_1}(U(X)-U(X'))(Y-Y')/D. \tag{7} $$
Four hits require the sum of (7) and $A\Delta z_j$ to be within
$4T^{-0.13}$ of an integer. If all four lie in $I_j$, the whole
range between the extreme arguments is in this interval. Thus (5)
and two integrations show that, for distinct pairs,
$$ |A\Delta z_j|=
 |A|\, T^{-2.10+o(1)} b^{-i_0-i_1}
      {|X-X'||Y-Y'|\over D^2}. \tag{8} $$
The sign of the second derivative does not change. If either pair
coincides the mixed difference vanishes.

### Smaller residual twist, $|A|\le T^3$

Use adjacent blocks $i_1=i_0+\ell$, starting at $i_0\ge4k$,
with at least $\tau\ell/2$ unit positions in the first block.
To find one, tile starting at $4k$ and ignore the last full block
and remainder. At most $12k+2\ell<\tau L/2$ of the original
positions are unavailable. The remaining full first-block choices
cover at least $\tau L/2$ unit positions. By (8) the smooth mixed
difference is negligible, at most $T^{3-2.10-8+o(1)}$.
Since $4T^{-0.13}+T^{-7+o(1)}<1/D^2$, four hits force
$$ D^2\mid p(U(X)-U(X'))(Y-Y'). $$
The probability of $U(X)=U(X')$ is at most
$(2/b)^{\tau\ell/2}$ by (3), since for each unit position an
output digit has at most two preimages. Otherwise with $X,X',Y$
fixed this puts $Y'$ in one class of modulus at least $D/p$
by the gcd bound. Its conditional probability is at most
$(1+p)/D$. Both costs save a fixed power since $p=T^{o(1)}$.

### Larger residual twist, $T^3<|A|\le Q T^{1.2+o(1)}$

Take
$$ i_0=\lfloor 0.30k\rfloor,\qquad
 i_1=\lfloor\log_b |A|-2.35k\rfloor. $$
Now $i_1-i_0\ge(0.35-o(1))k$ at the lower end, and
$i_1\le L-8k-(1.15-o(1))k$ at the upper end. The blocks fit.
No activity hypothesis is required in these particular blocks.
The absolute value in (7) is at most
$p D b^{i_0-i_1}\le T^{-0.33+o(1)}$. If $X\ne X'$ and $Y\ne Y'$,
(8) gives
$$ T^{-0.09+o(1)}\le |A\Delta z_j|\le T^{-0.05+o(1)}, $$
since $|A|b^{-i_0-i_1}=T^{2.05+o(1)}$. The sum is too small
to approach a nonzero integer and too large in magnitude to
approach zero at tolerance $4T^{-0.13}$. Hence four hits cost
at most $2/D$ in probability.

In both cases the fourth power of the conditional hit density is
at most the four-hit probability, by applying Cauchy–Schwarz twice
to the indicator on $[0,D)^2$. As the estimates are uniform in
the frozen digits, $|E_j|$ saves a fixed power. This contradicts
§3 and proves (1).

## 5. Free digit factors

**Proved in writing.** Let $f$ be a function of one digit with
$|f|\le1$. For a digit at position $j$ of a positive integer $u$,
the weight $f(d_j(u))$ is periodic modulo $b^{j+1}$.
Its normalized Fourier coefficients have absolute sum at most
$C b(1+\log(b^{j+1}))$: for a fixed digit, its indicator is one
interval whose Fourier coefficients have harmonic decay by
the geometric sum. Sum over digits. For $0\le j<3L$ this bound
is polynomial in $b$, but for the claimed exponent one needs
to avoid the factor of order $L$ at **every** position.

Instead group all the prescribed factors on each power together.
Over its full digit range (length $2L$ or $3L$) use the finite
digit estimate in LS §1, equivalently the factorization in
[EX.6 §2](../../../EX/Q-CUBES.md). Each unrestricted factor
costs at most $b$, and each unused digit costs $C\log(2b)$
by the geometric sum. This gives total absolute coefficient mass
at most $b^u T^{o(1)}$ for $u$ free factors across both powers.
More generally a factor $\phi$ costs at most
$$
 \sum_{m=0}^{b-1}\sup_{0\le t\le1}
 \left|{1\over b}\sum_{x<b}\phi(x)e(-(m+t)x/b)\right|
$$
by bounding each digit of the frequency separately. Thus any
collection with the product of those costs at most $N^{\eta/2}$
is also allowed (put 1 at the other positions).

Every pair of frequencies adds a real cubic and a real quadratic
to $P$. Apply (1) termwise. For $u\le\eta L/2$ this gives
$N^{-\eta/2+o(1)}\le N^{-\eta/3}$ eventually. This explains why
uniformity in a completely arbitrary polynomial twist is useful,
even for digit tests far outside the selected middle positions.

## 6. Reproduction and limits of the checks

From this directory run `bash reproduce.sh /path/to/mathlib4` with
Python 3.9 or later and a Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Lean v4.36.0).
Use `GET_CACHE=1` for the imported modules if needed.

**Lean checked, ingredients only.** The file checks the polynomial
difference, the curvature identity, the block expansion and the
final exclusion of integers given the size inequalities. For
the curvature identity let $a,c$ be the two arguments in the first
column, $b',d'$ their translates in the second, with all four
letters denoting the **values** of $z_j$. For horizontal and vertical
steps $x,y$ in $t$, respectively, the identity is
$$
 (b'+c-a-d') W_0^2(a+b')(c+d')(a+c)(b'+d')
    =xy(a+b'+c+d').
$$
This gives (8) directly as well, since each value is between $1/b$
and one. All four axiom lists are contained in the standard three
(propext, Classical.choice and Quot.sound). The analytic estimates
and the theorem itself are in writing.

**Measured controls only.** With the supplied seed I get 504
outward-rounded enclosures of the large-twist mixed difference
using integer square roots, 6,500 integer reductions, 11,600 scaled
differences and 635,706 translations (451,916 changes of the joint
view, within the elementary bound). The reduction tests include
6,079 failures when the multiplier $v$ is omitted from the frequency
term. In 600 of the scaled differences the modulus for the other
step is smaller than $D$, so the proof retains the cost of $p$
in the adjacent-block estimate. The controls exercise individual
steps at test scales. They supply neither a base threshold nor a
numerical exponent for (1).
