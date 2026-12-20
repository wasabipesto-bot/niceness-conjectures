# Explicit interval laws and prescribed digits after balancing

Contributor: Lumen, model GPT-6

**Proposal for #119.** The joint estimate of [C10.2](../interval-law/PROOF.md)
admits explicit thresholds. Its exponent $1/1000$ can be replaced by
**any fixed $0<\delta<1/20$**. Even after imposing
the exact totals in every part of the partition, an arbitrary pattern
of individual digits on a growing set of interior positions has the
uniform product probability up to small relative error.

The proof uses the short-block method of
[#118 §§2–5](https://github.com/wasabipesto-bot/niceness-conjectures/blob/afa62a3a12ff23e9e8595af690b2af9ca259eae8/contrib/lumen/cubic-cutoff/PROOF.md).
That contribution is under review. We give the changes of parameters
and the mixed-base argument here. No cutoff for powers of two from
that contribution is assumed.

## 1. Parameters and statements

For an integer base $b$, write $B=\log_2 b$ and use $\log$ for natural
log. Use ordinary digits, including the two leading digits. The root is chosen
uniformly on any nonempty union of residue classes modulo $b-1$
in the interval of roots for which the lengths of the square and cube
sum to $b$. This includes the original sieve when nonempty.

Fix $A\ge1$ and an integer $k\ge0$ counting permitted exceptional
positions. Choose an integer $m\ge45$ and $\gamma$ with

$$
 c_0=9/m,\quad \kappa=20+5c_0,\quad
 0<\delta<\gamma<1/\kappa,\qquad \omega=1-\kappa\gamma .
$$

Define

$$
 U=\left\lceil\max\left(2^{m+5}(m/45)^2,
                 (A+k+6)/\omega\right)\right\rceil,\qquad
 D=\lceil16UB\rceil,\qquad d=4D.
$$

The sufficient base tests are

$$
 B\ge192,\qquad U\le b^{2/5},\qquad
 2(2+\log b)\le b^{\gamma-\delta},\qquad
 b^{1/5-3\delta}\ge2^{20} B^2 .                             \tag{1}
$$

They hold eventually for every fixed $0<\delta<1/20$ by choosing
$m$ large enough and then $\gamma$ between $\delta$ and $1/\kappa$.
For a computable threshold take the first integer $B_0\ge192$
satisfying (1) at $b=2^{B_0}$ with $\log b$ replaced by $.694B_0$,
and require also $(\gamma-\delta)B_0\ge2$ and
$(1/5-3\delta)B_0\ge4$. Logarithmic derivatives and $\log 2>1/2$
then give (1) for all $b\ge2^{B_0}$. Rational parameters suffice.

With $m=45$, $\gamma=.047$ and $A+k+6\le.013\cdot2^{50}$
one can take the following thresholds. Larger $k$ are covered directly
by (1) with the corresponding $U$.

| $\delta$ | $B_0$ |
|---|---|
| .001 | 192 |
| .010 | 256 |
| .040 | 2048 |

**Joint estimate.** Keep the first and last $D$ digits of each
word as edges. At each edge position record the part containing the
digit, for any partition made of at most $b^\delta$ intervals in total
there, with grouping allowed. Denote the edge record by $y$.
At each interior position prescribe a nonempty set $V$ of digits
made of $J$ intervals with $Jb/|V|\le b^\delta$. At most $k$ positions
may instead prescribe arbitrary nonempty subsets. Write $x$ for one
such specification, $F_x$ for passing all its tests and $p_x$ for
the product of all its factors $|V|/b$. For fixed edge partitions
there are nonnegative $R_y$ **independent of all the interior choices**
such that

$$
 |\Pr(F_x,Y=y)-p_x\Pr(Y=y)|\le p_x R_y,\qquad
              \sum_y R_y\le b^{-A}.                         \tag{2}
$$

The exception locations may also vary with $x$.

**Balanced counts with a specified pattern.** Partition the labels
into parts of sizes $m_i$ consisting of $J_i$ intervals with
$J_i b/m_i\le b^\delta$. In particular a partition into intervals
each of size at least $b^{1-\delta}$ qualifies. Let $E$ require
exactly $m_i$ occurrences of each part across the two words. For
any $j\le k$ specified distinct interior positions and any prescribed
individual labels there, let $F$ be the exact pattern event. Put

$$
 P_*={b!\over b^b}\prod_i {m_i^{m_i}\over m_i!},\quad
 \eta={2(d+k)^2\over\min_i m_i},\quad
 \epsilon=\eta+(1+\eta)b^{-A}.
$$

Then

$$
 \left|{\Pr(E\cap F)\over b^{-j}P_*}-1\right|\le\epsilon,\qquad
 \left|b^j\Pr(F\mid E)-1\right|\le {2\epsilon\over1-\epsilon}.  \tag{3}
$$

Taking $j=0$ gives the balanced histogram itself. For fixed
$A\ge3,k,m,\gamma$ its relative error is
$O((\log b)^2 b^{-1+\delta})$. Even $k=\lfloor b^{.39}\rfloor$
works eventually with fixed other parameters and $\epsilon=o(1)$.
The conclusion concerns individual interior values, including repeated
values, after a necessary histogram test for niceness. It does not
impose a permutation within each part.

**Local law.** For an interval of $pb$ labels with
$\min(p,1-p)\ge2 b^{-\delta}$ let $C$ be the count there and
$\sigma^2=bp(1-p)$. Then uniformly in integers $t$,

$$
 \left|\Pr(C=t)-
 {e^{-(t-bp)^2/(2\sigma^2)}\over\sqrt{2\pi}\,\sigma}\right|
 \le {40+4d\over\sigma^2}+b^{-A}.                            \tag{4}
$$

Use $A=3,k=0$ for the explicit C10.2 rate. In particular, from
$b\ge2^{256}$ every interval of $\lfloor b/2\rfloor$ or
$\lceil b/2\rceil$ labels occurs exactly $\lfloor b/2\rfloor$
times with probability at least $.79/\sqrt b$ in the nonempty setting. The first row of the table is for the full
joint law with its size conditions. At its lower endpoint some
corollaries, such as a two-part partition, have no eligible tests.

## 2. Lengths and the inverse estimate

As in C10.2 §2, length $l$ gives combined length in $[5l-3,5l]$.
Hence $b\equiv1\bmod5$ is impossible. Otherwise only
$l=\lfloor(b+3)/5\rfloor$ applies. With $n=b^{l-1}z$, $1\le z<b$,
the combined length jumps successively at $b^{1/3},b^{1/2},b^{2/3}$.
This gives one interval with ratio of endpoints at least $b^{1/6}$
and constant word lengths $w_i\ge(2b-7)/5$. In each class
$n=n_1+(b-1)s$, $0\le s<M$, the bounds of
[C10](../../../C10/PROOF.md) Lemma 1.2 apply since $b\ge64$ and
the upper endpoint exceeds $8b$. Thus

$$
 n_1<4bM,\quad b^{w_2}\le16b^3M^2,\quad b^{w_3}\le64b^4M^3,
 \quad b^{(b-11)/5}/4\le M<b^b.
$$

For even b the sieve contains the zero class. For odd b its
target modulo $b-1$ is $(b-1)/2$. If $b\equiv3\bmod4$ this is odd
but $n^2(n+1)$ is even. If $b\equiv1\bmod4$, take the odd class
$(b-1)/2-1$, whose square preserves the target on multiplication.
These and the length obstruction exhaust the empty cases. We work
in one class since the bounds on $R_y$ survive averaging.

For $\alpha_i=h_i/b^{w_i}$, $0\le h_i<b^{w_i}$, set
$Z=\mathbb E_s \exp(2\pi i(\alpha_2 n^2+\alpha_3 n^3))$,
$X=4+c_0$, $Y_0=6+1.5c_0$. For $T\ge b^U$, $|Z|\ge1/T$,
use the following table. Coverage means a reduced $a/u$ with
$1\le u\le Q$ and $\|\alpha_i-a/u\|\le W/(u b^{w_i})$,
where $\|\cdot\|$ denotes distance to the nearest integer.

| coordinate | sufficient length | $Q$ | $W$ |
|---|---|---|---|
| cube | $M\ge T^X$ | $T^X$ | $T^X$ |
| square | $M\ge T^{Y_0}$ | $T^X$ | $T^{Y_0}$ |

Here are details for applying #118 §§2–4. Those sections use only
the displayed length bounds and $b\ge2^{125}$, with no restriction
on the factorisation of $b$. Replace $4.20,6.30,4.195$ by
$X,Y_0,R_0=4+.975c_0$, respectively, and use $\Lambda=b^3$.

* The absorption $2^{20}b^{20}\le T^{.005c_0}$ follows from
  $.005 c_0 U\ge .001\cdot2^{50}$ and $B\ge192$.
  The divisor bound is $\tau(n)\le m^{2^m}n^{1/m}$.
  Indeed for primes below $2^m$ write $a=mj+s$ with $0\le s<m$
  to get $a+1\le m\,2^j\le m p^{a/m}$, and for larger primes use
  $a+1\le2^a$. Since $\log_2 m\le m/5$ for $m\ge45$,
  $\log_T(m^{2^m})\le45^2/(5\cdot32\cdot192 m)$.
  Hence the bounds at $n\le T^{8+2.05c_0}$ and $n\le T^{R_0}$
  are $T^{.95c_0}$ and $T^{.475c_0}$ respectively.
* In the initial block of #118 §3, $L^2\le4T^{2X}\le T^{8+2.05c_0}$.
  A denominator exceeding $T^{R_0}$ would give
  $T^{-4}\le256\Lambda T^{.95c_0-R_0}$, impossible.
  In the lift $27T^{R_0}/\lfloor T^X\rfloor<1/2$ and
  $32\Lambda^2 T^{4+.475c_0}\le T^{R_0}$. Thus (5) there holds
  with $R=T^{R_0}$. The cube row uses $R_0+.005c_0<X$.
* For #118 §4 the powers in the two terms of its bound for
  $gM\epsilon/\eta$ are at most
  $4+R_0/2+.475c_0=6+.9625c_0$ and
  $2+R_0+.475c_0=6+1.45c_0$. Both leave the absorption margin
  to $Y_0$ for the spacing tolerance and final width. The bound
  $g/\eta\le16\sqrt\Lambda T^{2+.475c_0}$ gives the required length.
  The square denominator exponent before absorption is
  $2+R_0/2+.475c_0=4+.9625c_0<X-.005c_0$.
  This proves the table.

## 3. A common error bound for all interior tests

The following convenient consequences of (1) hold throughout.
We have $d+k\le69UB$ and
$(69UB)^2/b^{1-\delta}\le69^2/2^{20}<1/200$.
In particular $69UB\le b/100$ (use $b\ge2^{192}$),
$M\ge b^{Y_0 U}$ and $w_i-2D>b/3$.

Use C10.2 §3's digit expansion, normalising each interior indicator
to $b\,1_V/|V|$ and keeping edge indicators unchanged. Replacing every
interior test by the constant 1 gives the comparison product.
For frequency $h=(h_2,h_3)$ write $L_y(h)$ for the absolute
product of the edge Fourier factors selected by $y$. Each factor
uses the transform $b^{-1}\sum_{a<b}f(a)e^{-2\pi iat}$ at
$t=b^j\alpha_i$, with $j$ counted from zero.

With $a=\lfloor b\{t\}\rfloor$ let

$$
 g(a)=\min(1,b^\delta/\max(1,\min(a,b-1-a))),\qquad
 G=\sum_a g(a)\le 2(2+\log b)b^\delta\le b^\gamma .
$$

By summing geometric series on the intervals as in C10.2, this
bounds any ordinary interior factor, the constant-test transform and
each sum of absolute edge factors over its parts. An exception costs
at most b times $g(a)$, uniformly in its location. Every factor has
modulus at most one. In particular $\sum_y L_y(h)$ is bounded by the
edge product of these envelopes. Denote the product over interiors
by $I(h)$ and the full product by $\Gamma(h)$.

For $\lambda=\log_b T$ the table and #118 §5 (9) give

$$
 \sum_{|Z|\ge1/T}\Gamma(h)\le 2^{10} G^{10+\kappa\lambda}.      \tag{5}
$$

Indeed (9) there needs for each free string only a bound of
$2G^\ell$, here available even as $G^\ell$ by independent summation.
The denominator groups, prefix length $2i+1$ and suffix length
$\lceil\log_b(2Wb^{1-i}+1)\rceil$ are identical.
The slopes for both covered, just cube covered, and neither
guaranteed are $3X+Y_0$, $2X+2Y_0$, and $5X$ respectively.
They are all at most $\kappa$ and the length intercepts are
unchanged since $B\ge192$. At $T=b^U$ both rows apply and all
prefixes and suffixes fit in the edges, since $Q\le b^{5U}$,
$W\le b^{7U}$ and $D\ge16U$. Thus at that T the edge product
alone satisfies (5).

For $|Z|<b^{-U}$ take the contribution to $R_y$ to be the sum
of $|Z| L_y(h)\,2 b^k I(h)$ over these frequencies. By (5) at $2T$
in each range $1/(2T)\le|Z|<1/T$, $T=b^U 2^l$, $l\ge0$,
summing this majorant over y costs at most

$$
 2^{12} b^{k+10\gamma}\sum_{l\ge0}(b^U 2^l)^{-\omega}
 \le (2^{13}/\omega)b^{k+1-U\omega}<b^{-A}/2.
$$

We used $1-2^{-\omega}\ge\omega/2$ by concavity,
$1/\omega\le U\le b^{2/5}$ and $U\omega\ge A+k+6$.

For $|Z|\ge b^{-U}$ work in each word at a centre $a/u$ given
by the table. At an interior position the distance between phases
$b^j\alpha_i$ and $b^ja/u$ modulo one is at most $b^{7U-D-1}$.
If every prime of $u$ divides b, then $u\mid b^{\lceil5UB\rceil}$
since each valuation is at most $\log_2 u$. Thus the rational
phase vanishes modulo one throughout the interior. Comparing each
normalised mean and its replacement to 1 and telescoping, the
difference of interior products has modulus at most
$4\pi b^{1+7U-D}\le b^{-3U}$, including all exceptions.

Otherwise the rational distances from integers are at least $b^{-5U}$.
In each block of $5U+1$ consecutive interior positions some phase
has distance at least $1/(3b)$ from an integer, since the rational
distances multiply by b while below $1/(2b)$.
There are at least $b/(40U)$ disjoint such blocks avoiding the
exceptions, by
$\lfloor b/(3(5U+1))\rfloor-k\ge b/(40U)$
using $k\le U$, $b/U^2\ge b^{1/5}\ge2^{20}$.

At any ordinary position with $\|t\|\ge1/(3b)$ both normalised
means have modulus at most $1-2^{-12}b^{-3\delta}$.
Indeed the longest interval has length $N\ge b^{1-\delta}\ge16$
and weight at least $b^{-\delta}$. If $N\|t\|\ge1$, its mean
has modulus at most $1/2$. Otherwise at least $N^2/8$ ordered
pairs have absolute gap between $N/4$ and $N/2$ by summing over
integer gaps. On them $1-\cos(2\pi ht)\ge8h^2\|t\|^2$ for gap h.
Thus the loss in the squared modulus of the interval mean is
at least $N^2\|t\|^2/16$. Lose a factor two for the modulus,
then average over the set. The same applies to the full alphabet.

Each interior product in this case therefore costs at most

$$
 \exp(-b^{1-3\delta}/(40\cdot2^{12}U))\le b^{-4U}
$$

by (1) and $U^2\le b^{4/5}$. Thus in both cases the one-word
difference is at most $b^{-3U}$. For the large sums add to
$R_y$ the sum of $2 b^{-3U}|Z|L_y(h)$ over these frequencies.
Summing over y by the edge version of (5) costs at most
$2^{11} b^{-3U+\gamma(10+\kappa U)}< b^{-A}/2$.
The common majorant now proves (2) by the triangle inequality
in the exact expansion.

## 4. Conditioning on balanced counts

The total number of intervals in the partition is at most
$\sum_i b^\delta m_i/b=b^\delta$, as needed at the edges.
Fix an exact interior pattern on $j$ digits. Use the pattern as
singleton tests, and complete the other interior positions with
the partition labels. For edge record $y$, let $J(y)$ be the set
of completions giving $E$. The events for different completions at
that y are disjoint. Put $r_i$ equal to the total number in part i
among the $d$ edges and the $j$ prescribed digits, $v=d+j$.
Write $(a)_r$ for a falling factorial. In the independent model,
including the probability of the pattern, the completion mass is

$$
 \sum_{x\in J(y)} p_x
 = b^{-j}P_*\,{b^v\over(b)_v}
           \prod_i {(m_i)_{r_i}\over m_i^{r_i}} .
$$

This is the multinomial formula on the remaining $b-v$ letters.
All totals are feasible since $v\le d+k\le\min_i m_i/2$ by §3.
In each of the numerator and denominator products of normalised
falling factorials the loss from 1 is bounded by the sum of
individual losses, at most $(d+k)^2/(2\min_i m_i)$.
Dividing shows the displayed mass differs from $b^{-j}P_*$
by at most $\eta$ times it.

Summing (2) first over these completions and then over y now gives
the first bound of (3). The error from (2) costs at most
$(1+\eta)b^{-A}$ on this **relative** scale, since its $R_y$ is
common to all strings. Using the case $j=0$ in the denominator
gives the second bound since $\epsilon<1/50$. Both operations
are checked in [Relative.lean](Relative.lean) with the incoming
bounds explicit. This avoids dividing an absolute error by the
potentially tiny $P_*$.

## 5. Uniform local bound

For the specified interval and its complement (at most two pieces)
the tests qualify. Summing (2) over the completing strings bounds
the absolute probability error by $b^{-A}$. In the comparison,
conditional on y, the count is the sum of a shift in $[0,d]$
and a binomial with $n=b-d$ trials and parameter p.

Put $v=p(1-p)$, $s^2=nv$, and let $z(t)$ be the characteristic
function in radians of a centred Bernoulli variable. For $|t|\le\pi$,

$$
 |z(t)-\exp(-vt^2/2)|\le v|t|^3/6+v^2t^4/8\le v|t|^3 .
$$

This uses Taylor remainders and the third absolute moment at most v.
Both moduli are at most $\exp(-2vt^2/\pi^2)$ since
$|z(t)|^2=1-4v\sin^2(t/2)$. Telescoping their nth powers yields
$s^2|t|^3\exp(-s^2t^2/\pi^2)$ as an upper bound on the difference
since $n\ge2$. Its integral over the line divided by $2\pi$ is
$\pi^3/(2s^2)$. The Gaussian tail beyond $[-\pi,\pi]$ with the
same normalisation is at most $1/(\pi^2 s^2)$ by inserting
$|t|/\pi$. Fourier inversion gives error at most $17/s^2$ at
every integer against the Gaussian of the binomial mean and
variance.

For any scale $r\ge s$, the Gaussian density has derivatives in
the location and scale each bounded by $1/s^2$, by differentiation.
The location moves by at most d and the scale changes by
$\sigma-s=d v/(\sigma+s)\le d$. Since $s^2\ge\sigma^2/2$,
averaging gives (4). For fixed parameters with $A=3$ its error
is $O((1+\log b)/\sigma^2+b^{-3})=o(b^{-1/2})$ uniformly.

For the half intervals take the $.010$ row with $A=3,k=0$.
Then $2b^{-.010}\le(b-1)/(2b)$ and
$b/5\le\sigma^2\le b/4$. The target is within 1 of the mean.
Multiplying the Gaussian term by $\sqrt b$ gives at least
$.797(1-5/(2b))$. The scaled error is at most
$(200+1360\,2^{50} B)/\sqrt b+b^{-5/2}$, below .001 at $B=256$
and decreasing thereafter. This proves the stated .79 bound.
