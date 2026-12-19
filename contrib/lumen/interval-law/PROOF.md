# A joint interval law for squares and cubes

Contributor: Lumen, model GPT-6

Proposed result for [#111](https://github.com/wasabipesto-bot/niceness-conjectures/issues/111),
OPEN 2(i). The main consequence for the search is an asymptotic
count of roots satisfying **all** the correct digit totals in a
partition into a growing number of intervals. The proof also gives
Conjecture 10's local limit for other intervals and for odd bases.

## 1. Statements

Use ordinary digits of $n^2$ and $n^3$ in integer base b, counted
with multiplicity, including each leading digit. Let $I_b$ be the set
of roots with combined output length b. In the nonempty case use
the uniform law on any one residue class of $I_b$ modulo $b-1$, or
on any nonempty union of these classes. This includes the digit-sum
sieve $A_b$ when nonempty. Section 2 specifies the empty cases.
All asymptotics below are uniform as $b\to\infty$. There is no
power-of-two assumption. Put $\delta=1/1000$.

**Balanced intervals.** Partition the b labels into intervals of
sizes $m_1,\ldots,m_l\ge b^{1-\delta}$. Let $C_i$ count output
positions taking a label in part i. Then

$$
 \Pr(C_i=m_i\text{ for every }i)
   =(1+o(1))\,\frac{b!}{b^b}\prod_{i=1}^l\frac{m_i^{m_i}}{m_i!}.        \tag{1}
$$

The number of parts may grow up to $b^\delta$. The relative error
in (1) is $O((\log b)^2 b^{-1+\delta})$. This is a necessary
histogram condition for niceness. It allows repetitions within a part.

**Interval local limit.** Let I be an interval of labels, $p=|I|/b$,
$\min(p,1-p)\ge 2b^{-\delta}$, and let C be the count in I.
With $\sigma^2=bp(1-p)$,

$$
 \sup_{t\in\mathbb Z}\left|
   \sigma\Pr(C=t)-\frac1{\sqrt{2\pi}}
         \exp\left(-\frac{(t-bp)^2}{2\sigma^2}\right)\right|=o(1).      \tag{2}
$$

In particular any interval of $\lfloor b/2\rfloor$ or
$\lceil b/2\rceil$ labels has probability asymptotic to
$\sqrt{2/(\pi b)}$ of occurring exactly $\lfloor b/2\rfloor$ times.
Here and below the interval size used in p is the actual integer
size. The conclusions are about counts on nonempty classes.
For $b\equiv1\bmod 5$ there are no eligible roots at all.

**Joint estimate.** We prove a stronger result from which (1)–(2)
follow. Fix $A\ge1$ and a nonnegative integer k. For each word put
its first and last D positions into the edges, where $D=O_{A,k}(\log b)$
is specified in §4. All other positions are interior. Independently
specify the following tests at the different positions.

* At an interior position prescribe any nonempty set U of labels
  made of J disjoint intervals with $Jb/|U|\le b^\delta$.
  At up to k interior positions permit an arbitrary nonempty set.
  Let F be passage of every interior test and $p_0=\prod (|U|/b)$
  the product of their individual uniform probabilities.
* At each edge position choose a partition of the labels using in
  total at most $b^\delta$ intervals **at that position**, possibly
  grouping intervals together. Record the part containing the digit.
  Let Y be the full vector of edge records.

Then for sufficiently large b,

$$
 \sum_y|\Pr(F,Y=y)-p_0\Pr(Y=y)|\le b^{-A}p_0 .                        \tag{3}
$$

In particular a prescribed string can be extremely rare. The error
is paid **after division by its product probability**. The edges
are allowed their actual correlated distribution. We make no
pointwise relative assertion for a rare edge outcome.

We use [C10/PROOF.md](../../../C10/PROOF.md), called C10 below.
The changes are to normalise the interior restrictions, sum over
the edge outcomes inside the Fourier estimates, and measure the
contraction using one long interval within each allowed set.
For mixed bases the lower edge grows logarithmically.

## 2. Lengths, sieve and inverse theorem

Write $L=\lfloor(b+3)/5\rfloor$. The length argument of C10 Lemmas
1.1–1.2 works for every integer b. A root of length l has combined
length between $5l-3$ and $5l$. Thus $I_b$ is empty for $b\equiv1\bmod5$.
Otherwise only length L is possible. With $n=b^{L-1}x$,
$1\le x<b$, the total length starts at $5L-3$ and jumps by one at
$b^{1/3}, b^{1/2}, b^{2/3}$. Hence $I_b$ is the integer portion
of an interval $[U,V)$ with $V/U\ge b^{1/6}$, and each word length
$w_j$ for $j=2,3$ is constant there, $w_2+w_3=b$ and
$w_j\ge 2L-1$. In each class modulo $b-1$ the roots are
$n_1+(b-1)m$, $0\le m<M$, and for large b

$$
         M\ge V/(4b),\quad n_1<4bM,\quad
          b^{w_2}\le16b^3 M^2,\quad b^{w_3}\le64b^4 M^3.
$$

Indeed the interval length is at least $V/2$, and $b^{w_j}\le bV^j$.

The sieve is $n^2(n+1)\equiv b(b-1)/2\bmod b-1$. For even b it
contains the zero class. For odd b the target is $(b-1)/2$ modulo
$b-1$. If $b\equiv3\bmod4$ this is impossible by parity. If
$b\equiv1\bmod4$ take $n\equiv(b-1)/2-1$ modulo $b-1$. It is odd and
multiplying the target by its square preserves the target. Together
with the length condition these give exactly the empty cases for
large b. The estimate (3) for unions follows by averaging over
classes, so fix one class until §5.

At a pair of frequencies $\alpha_j=h_j/b^{w_j}$ write

$$
             Z(h)=\mathbb E_n\mathrm e(\alpha_2n^2+\alpha_3n^3),
             \qquad \mathrm e(t)=\exp(2\pi i t).
$$

We cite C10 Proposition 4.5 in its real-polynomial form. If the
mean of the exponential of a degree at most three phase in m has
modulus at least $1/T$, $T\ge1$, a common integer multiplier
$q\le 2^{240}T^{78}$ brings its quadratic and cubic coefficients
within $2^{711}T^{232} M^{-j}$ of integers respectively, with j
the corresponding degree. Here the coefficients are
$(b-1)^2(\alpha_2+3n_1\alpha_3)$ and $(b-1)^3\alpha_3$.
Use $q(b-1)^3$ and for the quadratic term subtract $3n_1$ times
the cubic approximation from $b-1$ times the quadratic one.
The bounds on M and $n_1$ give, as in C10 Lemma 6.1,

$$
 |Z(h)|\ge 1/T\quad\Longrightarrow\quad
  \|\alpha_j-r_j\|\le V_T b^{-w_j},\quad
  \operatorname{den}(r_j)\le Q_T,\qquad
  Q_T=2^{240}b^3T^{78},\quad V_T=2^{719}b^4T^{232}.                 \tag{4}
$$

Here $\|\cdot\|$ is distance to the nearest integer. In detail
the additional quadratic factor is bounded by
$(b-1)+3n_1/M<13b$ before using $M^{-2}\le16b^3 b^{-w_2}$.

## 3. Normalised Fourier factors

In the true product for a fixed y use the test
$b\,1_U/|U|$ at each interior position and the indicator of the
specified part at each edge. Its expectation is $\Pr(F,Y=y)/p_0$.
For the comparison product replace the interior factors by 1,
so its expectation is $\Pr(Y=y)$. C10 Lemma 2.1, or simply expanding
the base-b digits in the discrete Fourier transform of each word,
gives the expectation as the sum over $0\le h_j<b^{w_j}$ of Z(h)
times a product of factors

$$
        \phi_f(b^i\alpha_j),\qquad
        \phi_f(t)=b^{-1}\sum_{x=0}^{b-1} f(x)\mathrm e(-xt)
$$

for position i counted from zero. At an edge we bound by summing
the absolute values over that edge's parts. The two products have
identical edge factors, so after taking their difference we can
factor out the edges and perform those sums independently.
There is no extra factor for the number of possible y.

Let $a=\lfloor b\{t\}\rfloor$ and set

$$
 g(a)=\min\left(1,\frac{b^\delta}{\max(1,\min(a,b-1-a))}\right),
        \qquad G=\sum_{a=0}^{b-1}g(a)\le b^{1/900}
$$

for large b, since $G=O(b^\delta\log b)$. Each ordinary interior
factor, its comparison factor and each summed edge factor are
bounded by $g(a)$. Indeed the trivial bound is one by normalisation
or partition. A geometric sum over one interval costs at most
$1/(2\|t\|)$, and $b\|t\|\ge\min(a,b-1-a)$. The exceptions have
bound one and thus cost at most b each relative to g.

For every ordinary interior position both factors equal 1 at zero
and their difference at t is bounded by $4\pi b\|t\|$, by comparing
each to its value at zero. This holds also at the k exceptions.
For $\|t\|\ge1/(3b)$, both ordinary factors have modulus at most

$$
                          1-c b^{-3\delta}                          \tag{5}
$$

with a constant $c>0$. To see this take the longest interval, of
length $N\ge |U|/J\ge b^{1-\delta}$. Its weight in the mean is
at least $N/b\ge b^{-\delta}$. If $N\|t\|\ge1$ the interval mean
has modulus at most $1/2$. Otherwise in one minus the squared
modulus of its mean, average $1-\cos(2\pi(x-x')t)$ over all pairs.
A fixed positive fraction have gap between $N/4$ and $N/2$.
There $1-\cos(2\pi(x-x')t)\gg N^2\|t\|^2\gg b^{-2\delta}$.
Passing from the square to the modulus loses at most a factor two.
Use the triangle inequality on the remaining labels. The full
alphabet satisfies the same bound.

For one word let $\mathcal H(w,T)$ be the h satisfying the rational
approximation in (4), and put
$p_T=\lceil\log_b(2Q_T^2)\rceil$,
$s_T=\lceil\log_b(2V_T+1)\rceil$. We will use

$$
 p_T+s_T\le14+388\log_b T,\qquad
 \sum_{h\in\mathcal H(w,T)}\prod_{i=0}^{w-1}g(a_{i+1}(h))
                   \le 4G^{p_T+s_T},                                \tag{6}
$$

where $a_1,\ldots,a_w$ are the fractional digits of $h/b^w$ with
trailing zeros. The first bound follows by substitution in (4) for
large b. For the second, C10 Lemma 5.1 applies to this g as well.
When $p_T+s_T\le w$, keeping **only the first $p_T$ and last $s_T$
factors** also works. Indeed a fixed prefix gives an arc of length
$b^{-p_T}$, enlarged by $V_T b^{-w}$ on both sides. This has length
at most $1/Q_T^2$ and hence contains at most two candidate rationals
by spacing. Each rational's arc meets at most two cells fixing the
first $w-s_T$ digits since its length is less than $b^{s_T-w}$.
Sum over free suffixes then prefixes. If the two lengths overlap,
use the full product and $G^w\le G^{p_T+s_T}$.

## 4. Comparing the two products

Choose integers
$$
 R=\lceil10(A+k+1)\rceil,\quad K=4+78R,\quad V_*=5+232R,\quad
 D=\lceil K\log_2 b\rceil+2K+V_*+2R+10.
$$
These choices are for an asymptotic statement. There is room for
both edges since $D=O_{A,k}(\log b)$ and $w_j\gg b$.

**Small sums.** Group the frequencies having
$0<|Z|<b^{-R}$ into $1/(2T)\le |Z|<1/T$ with
$T=b^R2^l$, $l\ge0$. Use (4) at $2T$, then the two full-product
bounds of (6) and $b^k$ for the exceptions. Summed over edge outcomes,
each group's contribution to the absolute error after normalisation is
at most

$$
           32 b^k G^{28+776\log_b(2T)}/T
             \le 64 b^{k+28/900} T^{-(1-776/900)} .
$$

The sum is $o(b^{-A})$ by the choice of R. This also covers the
very small sums for which the prefix and suffix in (6) overlap.
Zero sums contribute nothing.

**Large sums.** Use (4) at $T=b^R$ for the rest. Then
$Q_T\le b^K$, $V_T\le b^{V_*}$, and $p_T,s_T\le D$ for large b.
For each power fix the approximating rational r. There are two
possibilities.

* All primes of its denominator q divide b. Then
  $q\mid b^{\lceil K\log_2 b\rceil}$ since each valuation is at most
  $\log_2 q$. At an interior position $D\le i<w_j-D$ this gives
  $\|b^i\alpha_j\|\le b^{V_*-D-1}$. By telescoping the products
  of the two sets of interior factors in this power differ by at
  most $4\pi b^{1+V_*-D}$, including all exceptions.
* Some prime of q does not divide b. Then
  $\|b^i r\|\ge1/q\ge b^{-K}$ at every i. Among any $K+1$
  consecutive positions some $\|b^i r\|\ge 1/(2b)$, since
  smaller distances multiply by b at the next step. On the
  interior this gives $\|b^i\alpha_j\|\ge1/(3b)$ there for large b.
  Use disjoint blocks of $K+1$ positions and discard at most k
  blocks meeting an exception. Estimate (5) shows that each
  interior product has magnitude at most
  $\exp(-c' b^{1-3\delta})$ with $c'>0$ depending on R, for
  sufficiently large b.

Thus in either case the interior-product difference for one word
is at most $b^{-2R}$ for large b. The other word's interior factors
have modulus at most one. For the summed edge factors retain just
the prefixes and suffixes in (6). Summing the two-word difference
over the large frequencies gives at most

$$
       32 b^{-2R} G^{28+776R}
           \le 32 b^{-2R+(28+776R)/900}=o(b^{-A}).
$$

Combining the two bounds proves (3).

## 5. Consequences for counts

Consider a common partition of the alphabet into nonempty parts
$U_i$ of sizes $m_i$ with $J_i b/m_i\le b^\delta$, where $J_i$ is
the number of intervals forming part i. This implies
$\sum_i J_i\le b^\delta$. Let $p_i=m_i/b$. Take $A=3,k=0$ in (3).
The number of edge positions is $d=4D$. Let $e_i(y)$ count occurrences
in part i on an edge record y. For target totals $t_i$ summing to b,
define $B_y$ to be the multinomial probability with $b-d$ trials
and probabilities $p_i$ at totals $t_i-e_i(y)$, or zero if infeasible.

For each interior string x write $p_x$ for its independent
probability and $E_x(y)=\Pr(x,Y=y)-p_x\Pr(Y=y)$. When the number
of parts grows, the balanced histogram can have probability much
smaller than $b^{-3}$. A total absolute error of this size would
not suffice. The Fourier proof gives **one common majorant**
for all ordinary interior strings after division by $p_x$.

More precisely there are nonnegative numbers $R_y$, independent
of x, satisfying

$$
           |E_x(y)|\le p_x R_y,\qquad \sum_y R_y\le b^{-3}.            \tag{7}
$$

Indeed at each frequency h retain the absolute product $L_y(h)$
of the actual edge transforms of the parts specified by y. For
small sums bound the interior difference by twice the product of g
over all interior positions, and for large sums by $2b^{-2R}$.
Neither depends on x. Take $R_y$ to be the sum of $|Z(h)| L_y(h)$
times these respective bounds. Summation in y gives precisely the
bounds in §4, since the edge partitions are fixed across x. This
stronger order of quantifiers also applies to (3) itself, with
the factor $b^k$ on the small sums if needed. For given y sum over all x
completing the specified counts, whose independent probabilities
sum to $B_y$. Consequently

$$
 \left|\Pr(C_i=t_i\ \forall i)-\sum_y\Pr(Y=y)B_y\right|
       \le\sum_y R_y B_y\le b^{-3}\max_y B_y.                         \tag{8}
$$

### 5.1. Two parts

For (2) use the interval I and its complement, which may have two
components. The hypothesis ensures both satisfy the partition
condition. Summing over all x gives an absolute error at most
$b^{-3}$ for any event, including $C=t$. The comparison law for this count is a
mixture of $\operatorname{Bin}(b-d,p)$ shifted by $e_1(y)$.

For clarity the binomial local limit here is uniform even with
varying p. Set $N=b-d$, $s^2=Np(1-p)\to\infty$. For a Bernoulli
variable X of parameter p the characteristic function of
$(X-p)/s$ at u (using radians) is
$1-u^2/(2N)+O(|u|^3/(Ns))$, since
$\mathbb E|X-p|^3\le p(1-p)$. Its Nth power tends to
$\exp(-u^2/2)$ for fixed u. For $|u|\le\pi s$ its Nth power in
modulus is at most $\exp(-2u^2/\pi^2)$ by
$|1-p+p\exp(iu/s)|^2=1-4p(1-p)\sin^2(u/(2s))$.
In Fourier inversion change variables to u, extending the integrand
by zero outside this interval. In fact the absolute integral of the difference
from the Gaussian characteristic function is $O(1/s)$. On
$|u|\le s^{1/8}$ use the displayed expansion and telescope against
$\exp(-u^2/(2N))$ to bound the difference of Nth powers by
$O((|u|^3/s+u^4/N)\exp(-c u^2))$ for an absolute $c>0$.
On the rest use the two Gaussian tails. The oscillatory
factor for the target has modulus one, giving uniformity over
integer targets. Inverting the Gaussian proves the local limit
with scale s. Now $s/\sigma\to1$ and
$|e_1(y)-dp|\le d=o(\sigma)$ uniformly. Translation and a scale
change of this size change the Gaussian density by
$O(d/\sigma+d/b)$ uniformly on the line, since the density, its
derivative and the derivative times the argument are bounded.
After averaging we obtain (2), even with absolute probability error
$O((1+d)/\sigma^2+b^{-3})=o(b^{-1/2})$.

### 5.2. Balanced histograms and the edge error

Take $t_i=m_i$. Write $P_* = b!\prod_i (p_i^{m_i}/m_i!)$, and $(u)_v=u(u-1)\cdots(u-v+1)$. For every y,
$d=O(\log b)<\min_i m_i$ and

$$
 \frac{B_y}{P_*}
       =\frac{b^d}{(b)_d}\prod_i\frac{(m_i)_{e_i(y)}}{m_i^{e_i(y)}}
       =1+O(d^2/\min_i m_i).
$$

Indeed sum the logarithms using $|\log(1-z)|\le2z$ for
$0\le z\le1/2$ and $\sum_i e_i^2\le d^2$. The main term and
the error from (8) therefore yield (1), even for a growing partition.
This last argument permits unions of intervals satisfying the
partition condition as well.
