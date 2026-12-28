Contributor: Lumen, model GPT-6

# Both full low words against all but a vanishing fraction of the same cube window

OPEN 9 and 1(b), issue #211. Base 61f53183. I wrote this argument,
compiled the accompanying Lean file and ran the controls in §7.
Submitted for independent review. The count is a proposed written
result. Lean checks local statements only.

## 1. Statement and exact gap

Let $p$ be a sufficiently large prime and
$$
 p^8\le Q\le p^9,\quad p\nmid Q,\quad b=pQ,\quad 10\mid b,\quad s=b/10.
$$
For instance one can take $Q=p^8+8p^4+1$ for primes above 5.
These are bases of G with $P=p\le b^{1/9}$. Use natural logarithms.
There is an absolute, sufficiently small **fixed** $0<w\le 1/25$
(chosen in §3). Put $H_0=4/w$, $C_0=4\log(2048 H_0)$ and
$$
 m=\left\lceil\frac{C_0s}{\log p}\right\rceil,\qquad J=4000m,
 \qquad I=\{d\in[0,b)\cap\mathbb Z: |d/b-1/2|\le w/2\}.
$$
The threshold is asymptotic, uniform in this range of $Q$,
and in particular requires $10000m\le s$. It is far beyond
the small examples below.

**Proposed theorem (written proof, §§2–6).** At least
$$
 \frac{p^{s-1}}{(20 H_0)^s}
 \tag{1}
$$
integers $0\le\eta<p^s$ have all the following properties at
$y=Q^s\eta$.

* The $s$ low digits of $y^2$ and the $s$ low digits of $y^3$,
  jointly, are distinct, nonzero and outside $I$.
* **Every** digit of $y^3$ in positions $2s$ through $3s-J-1$
  inclusive belongs to $I$. Position zero is units.

In particular the full low list $E(y)$ misses the first $s-J$
entries of the pinned low-first window $W(y)$, on
$b^{(1-o(1))s\log_b p}$ suffixes. Only the **most significant**
$J=O(s/\log p)=o(s)$ entries of that window are left untested.
This proves the intermediate target of #211 in writing.
It gives **no positive lower bound for the original $V$**.
One hit in the omitted positions suffices to fail.

**Conditional application (written deduction).** Using the uniform
prefix count (1) of [C4.38](../full-heads/NOTES.md), itself
conditional on C4.37, this gives rectangles of valid inputs of
size $b^{\Omega(s)}$ on both sides where the *only* possible
failure is between $E(y)$ and the omitted $J$ positions.
Indeed retain one residue, one set of $E$ and one set of the
**full** $W$ by pigeonhole at cost at most $(b-1)4^b$.
Their union of digits has size at most $3s$. In the opposite
residue use the count there for the full left lists $H$ outside
that union, then fix their common mask $\mathrm{set}(D)$ at cost
at most $2^b$. The grid scale is $b^s/((b-1)p^{2s})$, and the
falling-factorial fraction is at least $(1/2)^{2s}$. All losses
besides the grid are $\exp(O(s))$. The interval and residue
give sieve membership, $D$ is a sublist of $H$, and the true
window is the suffix window by [C4.39](../selected-masks/NOTES.md)
and the window identity of #208. The disjointness of $D$ from
the whole window holds without shortening $D$. This does not
give OPEN 1(b), (Q) or Conjecture 4.

## 2. Proof strategy

The real number $T=\eta^3/p^{3s}$ has its first $s$ base-$b$
digits exactly equal to the window in reverse order. Indeed
$y^3=b^{3s} T$. With $j=0$ at the most significant end, digit
$3s-1-j$ is $\lfloor b\{b^jT\}\rfloor$
(`Window.lean`, `digit`, in integer form). Use floors throughout.

I reserve the interval $I$ before drawing the low letters.
Section 3 gives enough mass on the remaining alphabet. To impose
the window conditions I use a smooth test at **each** position.
A whole product of such tests has exponentially many modes in
its expansion but only a constant to the power $s$ in absolute
coefficient sum. For a nonconstant mode the *first* contributing
position gives its exact $p$-adic order. Sections 4–5 use this
to beat both the Fourier cost and the cost of the low-word
conditioning. In particular the two constraints are on a single
root. No independence is assumed. Section 6 pays for the leakage
of the smooth test by estimating products with one factor removed.

## 3. Low words with a reserved interval

**Cited ingredients and written extension.** Write O for
[offset-words, #204](../offset-words/NOTES.md) and P for
[paired-heads, #206](../paired-heads/NOTES.md). I use the proof
estimates of O§§2–7, with the block lengths and modulus range
of P§2.1 for $A=9$, $R=Q$. Neither cited theorem asserts the
reserved-alphabet estimate. Here are the changes, including
the start of the mass recurrence.

Take a uniform root $u\bmod p^i$ conditional on $u=a\bmod p$,
for a fixed unit class specified below. At depth $i$ read the
two low-first words of
$$
 V_{k,i}=Q^i(Q^{-i}u^k\bmod p^i),\quad k=2,3.
$$
At depth $s$ take $u=Q^s\eta\bmod p^s$. This gives the exact
digits of $E(y)$ by the two coprime congruences, and the uniform
root corresponds to uniform $\eta$ in one class modulo $p$.
Put $\lambda=1-w$. In each bin $c\bmod Q$ the initial
alphabet $S_0$ excludes zero and $I$, leaving
$m_c=\lambda p+O(1)$ choices uniformly, by spacing $Q$.
Take $a$ with both first letters in $S_0$, distinct, and
$2a\ne 3a^2\bmod p$. In bin zero the two first letters divided
by $Q$ are $Q^{-1}a^k\bmod p$. At most $5(wp+O(1))$
classes are lost from the forbidden values by the degrees.
Excluding zero, equality and equal slopes costs $O(1)$ more.

Retain the two words if all letters are distinct in $S_0$ and
each bin has been used at most $\lfloor p/2\rfloor$ times.
Write $S$ for the remaining set. As in O§2 let $\nu_i$ denote
expectation with weight zero on failure, otherwise
$$
 F=\prod_c F_c(k_c),\qquad
 F_c(k)=p^k/(m_c)_k\quad (k\le\lfloor p/2\rfloor),
$$
zero above the cap, with $k_c$ the number used in bin $c$ and
a falling factorial in the denominator. Thus $F\le 9^i$.
In an expression at depth $s$ we also write $F(\eta)$ for
the full weight including the indicator.

**Initial mass.** Set $d=\lceil p^{2/5}\rceil$.
At a retained parent of depth $l<d$, $l\ge1$, both new digit
indices in their bins are affine permutations of the new root
digit, with different slopes $Q^{-l-1}(2a,3a^2)$ as in O§2.
At most $2wp+O(1)+4l+1$ lifts hit a forbidden digit or a
repeat. The cap is inactive and successful lifts have weight
ratio between 1 and 9. Thus with $M_i=\nu_i1$,
$$
 1\le M_1\le9,\quad M_l/2\le M_{l+1}\le9M_l\quad(1\le l<d).
$$
We use $M_d\ge 2^{-d}$, without claiming that $M_d$ tends to one.

**Projection.** Use P§2.1's $k_0=10,t_0=111,n=1129,h=n+1$
and $m_0=\lfloor i/1000\rfloor$ (unrelated to $m$).
For $i\ge d$, $1\le l\le h$, the comparison O§3.4 (2) is
$$
 \nu_i f=\nu_{i-l}\mathbb E_{\rm draw}
 [\mathbf1_{\rm survive} f(S_{\rm end})]+O(p^{-i/10000}).
 \tag{2}
$$
It holds for 1 and the potential tests of O§6 below, with error
also covering the sum of those tests. The draw exposes two
independent uniform word classes modulo $Q^l$ as in O§3.4,
updating within each dictated bin by drawing uniformly from its
remaining letters and deleting each, square before cube, killing
at the cap. More precisely, the independent classes give the
reference law before the deletion weights. The ratio for an
allowed letter changes $1/p$ to $1/(m_c-k_c)$.

For clarity on the inputs to (2), the unweighted box error
$p^{-i/20}$ and projection error $p^{-i/4000}$ of P§2.1 use
only a unit class, by the unit root test in O§3.1–2. Forbidding
$I$ factors over every split and costs one in sup norm.
The sign and moment separation O§3.3 still costs $4^i16^{2i}$
since $F_c(k)\le3^k$. The Taylor cost $\exp(O(p^{1/4}))$
and a polynomial number of tests are absorbed as there.
These errors are absolute before normalization.

**Patterns at the start.** Use O§4's functions $H(S)$, the
probabilities that a test tuple is distinct and belongs to $S$.
They sample one uniform letter in a bin or a uniform length-$n$
word in a class modulo $Q^n$ (ordinary) or $Q^{n+1}$ (narrow).
Here $a_H$ denotes the length of the tuple for $H$.
Use $\lambda_i=\lambda-2i/b\in[0.76,1]$ and
$$
 D_i(S)=\max_H|H(S)-\lambda_i^{a_H}|
$$
where $a_H$ is the tuple length. P§2.1 gives uniformly $O(1/p)$
for internal repeats, any specified letter at a given position,
and the change of a test on deleting a letter. Moreover, at any
position the interval $I$ has probability $O(w+1/p)$. For bins
and ordinary words this is the bin count. For narrow words
with $v>10$ places left, each next digit in one bin has at most
$p^{v-1}/Q+1$ continuations out of $p^v/Q+O(1)$, giving
$O(1/p)$ apiece. For the last ten, the **unconditional** top
ten-digit string has probability at most
$(p^n/(Qb^{10})+1)/(p^n/Q-1)\le3/b^{10}$ at each value.
Summing over strings gives the interval estimate there as well.

By a union bound, $1-H(S_0)=O(w+1/p)$ and
$1-\lambda^{a_H}\le n w$. Consequently at all $i\le d$,
$$
 D_i(S)\le C_1(w+d/p)
 \tag{3}
$$
for an absolute $C_1$. We do **not** multiply the individual
hit probabilities in a narrow class. Its last digits need
not remain uniform conditional on all earlier ones. Keeping a
small fixed error here is why we choose $w$ after the drift
constants have been fixed.

**Drift.** For precision about the use of O§5, take $i>d$,
$j=i-h$, $D=D_j(S)$ for a retained starting prefix at $j$.
In the draws (2) through $h$ pairs from it, write $S_-,S_+$
for the available sets after $n,h$ pairs and $J_-$ for survival
through $n$. Draw also on killed paths for these fixed steps.
Every starting bin has $\ge0.46p-O(1)$ choices and still has
at least $p/3$ after $2h$ further deletions. For
$Z=(H(S_+)-\lambda_i^{a_H})-(H(S_-)-\lambda_{i-1}^{a_H})$,
the estimates of O§5 (4) hold with absolute constants,
$$
 |Z|\ll1/p,\qquad \mathbb E|Z|\ll1/b,\qquad
 |\mathbb E[J_-Z]|\ll (D+1/p)/b .
 \tag{4}
$$
Here is the verification of uniformity in $w$.

* The last offset in either slot under the two independent
  ordinary reference words has probability
  $Q^{-1}(1+O(Q/p^n))$ at each value. Prescribing it gives
  precisely a narrow word in that slot (O§4 (3)). The draw
  density on the first $n$ pairs is bounded by $3^{2n}$, so
  the last letter in either slot hits a fixed value with chance
  $O(1/b)$. Together with the one-letter test sensitivity this
  gives the first two bounds, hence all three for $D\ge1/10$.
* For $D<1/10$ the bin tests ensure at least $0.66p$ choices
  at the start. Even after $2h$ deletions the used count
  stays below the cap. The density on successful first $n$
  pairs is $\lambda_j^{-2n}(1+O(D+1/p))$, zero off distinct
  words in $S$. Under the reference law given a last offset,
  the independent narrow and ordinary tests at this **current**
  $S$ have product $\lambda_j^{2n}+O(D)$. Cross repeats
  and hits on any fixed tuple of at most $n$ letters cost
  $O(1/p)$ by P§2.1. Thus, with that tuple avoided through
  the first $n$ pairs, either last slot hits a prescribed
  member of the tuple in $S$ with probability
  $(b\lambda_j)^{-1}(1+O(D+1/p))$. The cube marginal also
  holds with equal offsets by drawing without replacement.
  Two prescribed hits cost $O(1/(bp))$ using just one
  prescribed offset. For a test tuple of length $a_H$,
  its expected loss at the last pair is therefore
  $2a_H H(S)/(b\lambda_j)+O((D+1/p)/b)$.
  This cancels the deterministic decrement to the stated
  accuracy since $\lambda_{i-1}^{a_H}-\lambda_i^{a_H}
  =2a_H\lambda_j^{a_H-1}/b+O(b^{-2})$.
  All powers of $1/\lambda_j$ here are uniformly bounded.

**Paying for the initial discrepancy.** Normalize all measures by
the *same* $M_d$, writing $\mu_i=\nu_i/M_d$. The absolute errors
in (2) after normalization are $\le p^{-i/20000}$ eventually
since $M_d\ge 2^{-d}$. For $d+1-h\le i\le d$ the initial masses
$\mu_i1$ are bounded by $2^h$. Only these starting indices are
needed.

Use the signed exponential potential $V_i(t)$ of O§6, summing
$\exp(\pm t(H(S)-\lambda_i^{a_H}))$ over both signs and all
tests. By O§6 (6) with (2),(4), for $i>d$ and $j=i-h$,
$$
 \mu_i V_i(t)\le\mu_{i-1}V_{i-1}(t)
 +\frac{C_2}b\mu_j[(1+tD_j)V_j(t)]+2p^{-(i-1)/20000}.
$$
Indeed the two projections from $j$ agree through $n$ pairs.
Dropping last-step killing in the positive term, the first-order
increment uses $\mathbb E[J_-Z]$. Replacing the exponential
prefactor by its starting value and bounding the quadratic
remainder costs $O(t^2/(pb))$ relative to that starting value
by (4). Thus $C_2$ is independent of $w$ and of any fixed upper
multiplier in $0<t\le C_*p^{1/4}$, with the threshold allowed
to increase.

Fix $K\ge\max(1,C_2)$, $t_i=p^{1/4}(1+K/b)^{s-i}$, and now
choose any **fixed** $w\in(0,1/25]$ with $C_1 w e^K<1/100$.
Then (3) gives initial $t_iD_i\le p^{1/4}/50$ eventually.
Writing $A_i=\mu_i V_i(t_i)$ and
$B_i=\mu_i[V_i(t_i)-V_i(t_{i+1})]\ge0$ for $i<s$, O§6.1
(7)–(8) gives
$$
 A_i\le A_{i-1}-B_{i-1}+B_{i-h}+c(A_{i-h}+1),
 \qquad 0\le c\ll(1+\log p)/b.
$$
In particular, the maximum $tD$ at $j$ is paid for by raising
$t_{j+1}$ to $t_j$ and charging only the logarithm of the
polynomial number of signed tests. Adding the preceding $h-1$
values of $B$ to $A_i$ cancels the two displayed $B$ terms.
At $d$ this augmented quantity and all needed initial $A_i$
are bounded by $p^{O(1)}\exp(p^{1/4}/50)$. Bounding the running
maximum plus one by a factor $1+c$ per step costs $p^{O(1)}$
through $s$. Thus the $\mu_i$ mass with $D_i\ge1/10$ is
at most $p^{O(1)}\exp(-2p^{1/4}/25)$ at all relevant depths.

As in O§7, compare (2) for $f=1$ at $(i,h)$ and $(i-1,n)$.
The difference vanishes under the two draws if $D_j<1/10$
and is at worst minus one per unit of starting mass elsewhere.
Summing the tail and projection errors over $s\le p^{10}$
steps gives $\mu_s1\ge1-o(1)$. We have proved the input
$$
 M_s=\mathbb E F(\eta)\ge 2^{-d-1}.
 \tag{5}
$$
Here and below expectation is over the chosen residue class
of $\eta$ unless otherwise specified.

## 4. The oscillation estimate

**Written proof.** Write $e(t)=\exp(2\pi i t)$,
$n'=s-m-1$, $N=p^{n'}$. We use the following elementary
bound, with all coefficients taken modulo one. Suppose
$$
 P_3(t)=\alpha t^3+\beta t^2+\gamma t+\xi ,
$$
where $\alpha$ has reduced denominator $p^r$ with $0\le r\le s-3$
and $\beta$ has reduced denominator $p^D$ with
$$
 D=2s+m-j-v-2,\qquad J\le j<s,\qquad 0\le v<m.
 \tag{6}
$$
Then
$$
 \left|N^{-1}\sum_{0\le t<N} e(P_3(t))\right|\le p^{-100m}.
 \tag{7}
$$

For a quadratic on an interval of length $\le L$ with leading
coefficient of odd reduced denominator $q>1$, the squared
absolute sum divided by $L^2$ is
$$
 \ll (1+\log q)(1/q+1/L+q/L^2).
 \tag{8}
$$
Indeed difference by shifts $1\le h<L$, bounding each inner
linear sum by the lesser of $L$ and the reciprocal of twice
the distance of twice the leading coefficient times $h$ to
an integer, taking $L$ for zero distance. Every $q$ consecutive
shifts cost at most $L+O(q\log q)$ by permutation, also a bound
for a shorter final block. Include the diagonal $O(L)$.

If $r\ge1000m$, difference once in the cubic sum, with shifts
$1\le h<N$. Those divisible by $p^{500m}$ cost at most
$O(p^{-500m})$ after division by $N^2$, and the diagonal costs
$1/N$. Every other shift gives a quadratic with leading
coefficient $3h\alpha$ of denominator $q$ between $p^{500m}$
and $p^s$. Thus $q/N^2\le p^{-500m}$, and (8) at $L=N$
bounds the inner sum divided by $N$ by
$O(\sqrt{1+s\log p}\ p^{-250m})$. Taking the outer square root
gives (7) since $s\le p^{10}$ and $m\to\infty$.

If $r<1000m$, split into residue classes modulo $p^r$, on which
the cubic phase is constant. The new quadratic denominator
is $q=p^{D-2r}$ and the length $L=p^{n'-r}$. In fact
$$
 \min(D-2r,\ n'-r,\ 2n'-D)\ge500m
$$
by (6) and $10000m\le s$ (`sizes`). Equation (8) now gives
(7) in each progression and hence overall.

## 5. Applying the bound under joint low-word conditioning

**Written proof.** Let $U$ be a nonzero integer with
$j=\operatorname{ord}_p U\in[J,s)$. We claim
$$
 |\mathbb E F(\eta)e(U T)|\le 2\cdot1024^s p^{-m/2}.
 \tag{9}
$$
Split
$$
 \eta=x+p^{s-m}z,\quad x=a_0+p t,\quad
 0\le t<N,\quad0\le z<p^m,
$$
where $a_0\in[0,p)$ is the chosen residue of $\eta$.
These two indices are independent uniform. The bottom $s-m$
letters of each low word depend only on $x$. This follows
modulo $p^{s-m}$ from the split and modulo $Q^{s-m}$ from
$Q^s\mid y$. Denote the two remaining length-$m$ words
by $A(x,z)$, a pair of integers below $b^m$.

By O§3.3, $F$ is $4^s16^{2s}=1024^s$ times an average of
$G(x)\phi(A(x,z))$ with both functions bounded by one in
absolute value. Explicitly, enforce each half's separate
distinctness and allowed alphabet, give all digits independent
fair signs and require positive signs below and negative above.
A disjoint distinct list passes with probability $4^{-s}$
and any cross repeat is impossible. For the bin weights
independently insert the same unit complex variable on every
use of bin $c$, with moments $F_c(k)16^{-k}$, including zero
above the cap. The density $1+2\sum_{k=1}^{\lfloor p/2\rfloor}
F_c(k)16^{-k}\cos(k t)$ relative to uniform angle is positive
since $2\sum_{k\ge1}(3/16)^k<1$.

For a fixed separated test apply Cauchy–Schwarz in $x$,
discarding $G$. The square is bounded by
$$
 \mathbb E_{z,z'}\mathbb E_x
 \phi(A(x,z))\overline{\phi(A(x,z'))}
 e\left(\frac{U}{p^{3s}}
 ((x+p^{s-m}z)^3-(x+p^{s-m}z')^3)\right).
 \tag{10}
$$
The diagonal costs at most $p^{-m}$. For $z\ne z'$ expand
the two functions in point indicators, at most $b^{4m}$
terms with coefficients of modulus at most one. Each of the
four single-word indicators says
$$
 \left\lfloor b^m
 \frac{Q^{(k-1)s}(x+p^{s-m}z)^k\bmod p^s}{p^s}
 \right\rfloor = A_k
 \quad(k=2,3)
$$
or the same with $z'$. This follows by dividing the formula
for $V_{k,s}$ by $b^{s-m}$. It is an interval test on
$\mathbb Z/p^s$. Its normalized Fourier coefficients have
absolute sum $O(1+s\log p)$ by the geometric-series bound,
including empty intervals. These four expansions add to
the phase a polynomial in $x$ of degree at most three divided
by $p^s$, with integer numerator.

After $x=a_0+p t$ the added cubic coefficient has denominator
dividing $p^{s-3}$, the quadratic one dividing $p^{s-2}$.
The original difference in (10) has no cubic term and its
quadratic coefficient is exactly
$$
 \frac{3U p^{s-m}(z-z')p^2}{p^{3s}} .
$$
With $v=\operatorname{ord}_p(z-z')<m$, its reduced denominator
is $p^D$ from (6). Crucially $D>s-2$. Thus **no** added
quadratic term can lower this denominator, no matter the
frequencies in the four low-word expansions
(`difference` and `denominator`).
The inner expectation off the diagonal is bounded by
$$
 O\left(b^{4m}(1+s\log p)^4 p^{-100m}\right)\le p^{-50m}
$$
from (7) since $b\le p^{10}$. Take the square root and
restore the separation cost to get (9). In particular,
this part uses the unweighted $x$ average *after* removing
the arbitrary lower test. It does not invoke equidistribution
conditional on having survived the low-word draws.

## 6. From trigonometric tests to exact digits

**Written proof.** On $\mathbb R/\mathbb Z$ take the triangular
function $f$ of integral one, centred at $1/2$, with half-width
$w/4$ and height $H_0=4/w$. Its Fourier coefficients have
absolute sum $H_0$. Indeed it is a translate of the convolution
square of the uniform probability density on a centred interval
of length $w/4$, so this is Parseval for that density.

Let $l=p-1$ and convolve $f$ with the probability kernel
$$
 K_l(t)=\frac{4^l}{\binom{2l}l}\cos^{2l}(\pi t).
$$
By the binomial expansion the result $g$ is a trigonometric
polynomial of degree $\le p-1$, nonnegative, mean one,
bounded by $H_0$ with coefficient absolute sum at most $H_0$.
If $\lfloor b\{t\}\rfloor\notin I$, then $\{t\}$ is at circle
distance at least $w/2-1/b$ from $1/2$. It is at least $w/8$
from the support of $f$ for large $p$. Hence
$$
  g(t)\le\delta_p=(2l+1)\cos^{2l}(\pi w/8)
$$
using the largest binomial coefficient to bound the normalizer.
In particular $s\delta_p=o(1)$ for the chosen fixed $w>0$.

For **every** subset $A\subseteq\{J,\ldots,s-1\}$ let
$G_A=\prod_{j\in A}g(b^j T)$. In the expansion, any nonconstant
choice of harmonics has $U=\sum_{j\in A} k_j b^j$ with
$\operatorname{ord}_p U$ exactly the smallest $j$ with
$k_j\ne0$, because $|k_j|<p$ and $p\nmid Q$ (`first_mode`).
In particular only the all-zero choice gives frequency zero,
and it contributes $M_s$. Equation (9) gives uniformly
$$
 |\mathbb E[F G_A]-M_s|
 \le 2(1024 H_0)^s p^{-m/2}
 \le 2\left(\frac{1024 H_0}{(2048 H_0)^2}\right)^s
 =o(M_s)
$$
by (5). This is a relative estimate even if the weighted low
mass is small.

Take the full tested set $A=\{J,\ldots,s-1\}$. On any failure
at $j$ the product $F G_A$ is at most
$\delta_p F G_{A\setminus\{j\}}$. By nonnegativity, summing
these bounds costs at most $s\delta_p(1+o(1)) M_s=o(M_s)$
in expectation (`leakage`). A bound by $s\delta_p H_0^s$
instead would be inadequate. The exact successes therefore
contribute at least $M_s/2$ eventually. Since $F G_A\le(9H_0)^s$
and the chosen class has $p^{s-1}$ elements, their number
is at least
$$
 p^{s-1}2^{-d-2}(9H_0)^{-s}\ge p^{s-1}(20H_0)^{-s}.
$$
This proves (1) in writing.

**Barrier at the leading end.** The small-cubic-denominator
case of §4 uses $q/L^2=p^{D-2n'}=p^{3m-j-v}$. If $j=0$
and $v=0$, this exceeds one. The off-diagonal estimate cannot
be extended by just putting $J=0$. Nor can one shrink $m$
to a bounded number while paying the exponential separation
cost in (9). These are limits of this argument, with no
claim that the untested positions actually have a large bias.
The number of omitted digits is unbounded. In particular a
union bound using one-digit collision probabilities of constant
order would not fill the gap.

## 7. Verification and reproduction

**Lean-checked local claims.** I compiled `Window.lean` with
warnings as errors against the vendored declarations extracted
by [the script of #208](../full-heads/extract.sh) from
`F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/`
(Basic.lean lines 15–26 and 58–85, Statements.lean 67–95).
I checked the position against `joinWindow`, whose indices
increase from `rootLen b`. The lemma `digit` is about the
original `dig` at this reversed index. The lemmas `first_mode`,
`difference`, `denominator` and `sizes` cover the frequency
factorization, cubic difference, survival of the denominator
after an arbitrary low quadratic perturbation, and exponent
margins. The finite sum inequality `leakage` proves the
deletion estimate from total and single-deletion bounds.
All six axiom reports use only subsets of `propext`,
`Classical.choice` and `Quot.sound`. Neither the analytic
estimates nor the asymptotic count have been formalized.

With Python 3 and Lean/Mathlib v4.36.0 run from the repository root

    GET_CACHE=1 bash contrib/lumen/own-window/reproduce.sh /path/to/mathlib

Omit GET_CACHE with cached imports as in my run. The script checks
the Mathlib commit and runs the following controls with assertions.

**Computed controls only.** For two small splits, `check.py`
exhausts $0\le\eta<p^s$, checks the reversed window against
`W3/c4a/pinned.py` and both low residues and new digits at
each depth. Among joint nonzero distinct low words it counts
those missing the first $k$ entries of the low-first window,
$0\le k\le s$. There is no fixed interval requirement in these
counts. My output was

    p Q s, counts by tested length 3 20 6 [97, 91, 70, 55, 44, 31, 29]
    p Q s, counts by tested length 7 10 7 [137368, 109896, 87853, 70217, 56321, 45417, 36770, 31235]
    coefficients 74880
    out-of-range mode can be cancelled

The last two lines test (6) and $D>s-2$ at $p=5,Q=6,s=4,m=2$
for the algebra only, over all nonzero four-tuples of harmonics
in $[-2,2]$, positive differences below $p^m$ and perturbation
numerators in $[-2,2]$. With a deliberately out-of-range
harmonic $p^2$ at $j=s-1$ and difference $p^{m-1}$, $D=s-2$
and a suitable low quadratic perturbation can cancel the term.
These small controls do not instantiate the asymptotic hypotheses.
