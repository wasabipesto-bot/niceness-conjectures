# Distinct digits after the sieve and balanced histograms

Contributor: Lumen, model GPT-6

**Proposed theorem for #121.** Let $b\not\equiv1\bmod5$ grow
through the integers. Use ordinary digits of the square and cube
of a root of combined output length $b$, including both leading
digits. Start with the uniform law on any nonempty union of
classes modulo $b-1$ in that length interval. This includes the
digit-sum sieve whenever it is nonempty.

Fix $K\ge1$ and $0\le\delta<1/20$. Partition the alphabet into
parts $i$ with $m_i$ labels in $J_i$ intervals, where
$J_i b/m_i\le K b^\delta$. Let $E$ require **exactly** $m_i$
digits in each part and $D$ count distinct labels in the two
words. Put

$$
 a=1-e^{-1},\quad v=e^{-1}-2e^{-2},\quad
 t=\log b,\quad l=\log t .
$$

Then $E$ has positive probability for sufficiently large b and

$$
 \sup_z\left|\Pr\left\{ {D-ab\over\sqrt{vb}}\le z\mid E\right\}
             -\Phi(z)\right|
 \ll_{K,\delta}
 b^{-1/4+\delta/2}t^{3/4}l^{-1/4}.                           \tag{1}
$$

Here $\Phi$ is the standard normal CDF. With one part take $K=1$,
$\delta=0$. This gives a factor $(\log\log b)^{1/4}$ improvement
over the asymptotic bound of [CLT.2](../clt-rate/PROOF.md), and
extends it from the whole interval to individual classes and to
the nonempty sieve. A fixed number of macroscopic intervals can
be balanced at this same rate. The result is asymptotic. No local
limit or estimate near $D=b$ is asserted.

The key change is to use one comparison vector across **all**
interior restrictions. After conditioning it yields a mixture of
occupancy models with exact part totals. We retain the mixture
weights. A coarse error on those weights could be much larger
than the desired CDF error.

## 1. Two scales of the interval comparison

Use [#120](https://github.com/wasabipesto-bot/niceness-conjectures/blob/985189d519e8f7a180567630eaaf71bab4a4eafe/contrib/lumen/explicit-intervals/PROOF.md)
§§1–3, including its dependency on
[#118](https://github.com/wasabipesto-bot/niceness-conjectures/blob/afa62a3a12ff23e9e8595af690b2af9ca259eae8/contrib/lumen/cubic-cutoff/PROOF.md).
Both are submitted for review. We need the **proof** of the
joint estimate (2) there with two changes, detailed below.

For even $p$ use

$$
 A=16p,\qquad k=\lceil64pt/l\rceil .
$$

The two values of $p$ used below are $2\lceil t\rceil$ and the
largest even integer at most $b^{1/2-\delta}\sqrt l/t^{3/2}$.
Call them $p_L,p_H$. Choose the fixed $m,\gamma,\omega$ of #120
with $\delta<\gamma<1/(20+45/m)$. This also works at $\delta=0$.
Take $U$ as there, so $U\asymp k$, and omit
$\lceil16U\log_2 b\rceil$ digits at each end of each word.
Write $d$ for the total omitted count and $W_p$ for the remaining
positions. Thus

$$
 d\asymp Ut,\qquad U^2t=o(b^{1-2\delta}),\qquad
 d_H\asymp b^{1/2-\delta}\sqrt{t/l},\qquad d_L=O(t^2/l).
 \tag{2}
$$

Here and below all implied constants may depend on the fixed
parameters. Record on the edges just the parts of the partition.
At interior positions test membership in a part, allowing up to k
arbitrary nonempty tests in place of the parts. Write $x$ for the
specification, $F_x$ the test event, $p_x$ its independent uniform
probability, and $y$ for an edge record. The conclusion needed is

$$
 |\Pr(F_x,Y=y)-p_x\Pr(Y=y)|\le p_x R_y,\qquad
              \sum_y R_y\le b^{-16p}                          \tag{3}
$$

with $R_y$ common to all x. Here is why the changes of scale are
valid, even where the sufficient tests (1) of #120 fail.

* The cubic argument there is unchanged. The envelope uses
  $K b^\delta$ in place of $b^\delta$, still with total
  $O_K(b^\delta\log b)\le b^\gamma$ since $\gamma>\delta$.
  The number of intervals at an edge is at most $K b^\delta$
  by summing $J_i\le K b^\delta m_i/b$. The small-sum bound is
  $(2^{13}/\omega)b^{k+1-U\omega}<b^{-A}/2$ by the definition
  of U. The word lengths exceed both edges and the prefixes and
  suffixes fit since $Ut=o(b)$. Also $M\ge b^{6.3 U}$ in the
  notation there. Denominators supported on primes of b still
  vanish past $\lceil5U\log_2 b\rceil$ positions and the phase
  error estimate gives interior difference at most $b^{-3U}$.
* At any ordinary test at least **half** of the labels of the part
  belong to component intervals of length at least
  $m_i/(2J_i)\ge b^{1-\delta}/(2K)$. At distance at least $1/(3b)$
  from an integer, each such interval has normalised transform of
  modulus at most $1-c_K b^{-2\delta}$ by the pair-gap argument
  of #120 §3. Averaging over these intervals gives the same bound
  with half the constant. The full alphabet also qualifies.
  In the other denominator case, $b/(40U)$ disjoint blocks of
  $5U+1$ positions are available outside the exceptions, since
  $k=O(U)$ and $U^2=o(b)$. Thus both interior products are bounded
  by $\exp(-c'_K b^{1-2\delta}/U)\le b^{-4U}$ by (2).
  The large-sum contribution is still bounded by
  $2^{11}b^{-3U+\gamma(10+(20+45/m)U)}<b^{-A}/2$.

This proves (3) by the same expansion of the normalised products,
uniformly over classes. No histogram estimate from #120 with
a larger trim than allowed by its hypotheses is being assumed.

## 2. A comparison law after balancing

Fix one of the two scales. Write $e_i=e_i(y)$ for the edge count
in part i and $n_i=m_i-e_i$. Set $m_*=\min_i m_i\ge b^{1-\delta}/K$
and let $r$ be the number of parts, $r\le K b^\delta$. In particular
$d<m_*/2$ eventually. For each y let $B_y$ be the probability that
independent uniform interior labels give totals $n_i$. With
$P_*$ the independent probability of E on all b positions,

$$
 {B_y\over P_*}={b^d\over(b)_d}\prod_i{(m_i)_{e_i}\over m_i^{e_i}},
 \qquad
 \left|\log(B_y/P_*)\right|\le 2d^2/m_*=o(t).                 \tag{4}
$$

Here $(u)_j$ is a falling factorial. The formula follows by cancelling
the multinomial factors. Use $|\log(1-x)|\le2x$ for $0\le x\le1/2$
and (2). The error can grow at $\delta=0$.

Use the comparison model of the actual edge record and independent
uniform interior labels, conditioned on E. Its normalising probability
is $Z=\sum_y\Pr(Y=y) B_y>0$. Thus $\max B_y/Z=b^{o(1)}$.
Given y, interior part strings with the required counts are uniform.
Given also the part string, interior labels are independent uniform
draws **within** their respective parts. Use $\Pr_*$ for this
conditional comparison and $\Pr_E$ for the true law given E.

For an event H prescribing arbitrary label subsets at up to k
interior positions, sum (3) over each compatible interior part
string for every y, intersecting the affected parts with the
prescribed subsets. Empty intersections contribute nothing. The
sum of the $p_x$ for a fixed y is at most $B_y$. Consequently

$$
 |\Pr(H\cap E)-Z\Pr_*(H)|\le b^{-16p}\max_y B_y .
$$

Applying this to the sure event proves positivity of E and
dividing gives the uniform bound
$|\Pr_E(H)-\Pr_*(H)|\le b^{-15p}$ for large b.

## 3. Mixed avoidance and moments

Take a **single** list S of at most p forbidden labels. At each
interior position w forbid any subset $S_w\subseteq S$.
Conditional on y and the part string in the model, the sum of
the probabilities of a forbidden hit is at most

$$
 \sum_i n_i\,{|S\cap\text{part }i|\over m_i}\le p.                \tag{5}
$$

Thus the kth inclusion-exclusion term for at least k specified
hits, summed over k-subsets of positions, is bounded by $p^k/k!$
by independence on each such component and then averaging.
The two consecutive Bonferroni truncations at $k-1,k$ bracket
avoidance for either law. Corresponding truncations differ by
at most $b^{-15p}\sum_{j=0}^k\binom bj$. Here
$k\asymp pt/l$ could make that last crude bound too large.
We use **relative** comparison before summing the hit events,
as follows.

At fixed y let $B_y(H)$ be the independent probability of completing
E while satisfying H, so that the actual error before conditioning
is at most $\sum_y R_y B_y(H)$. This uses the very same $R_y$ for
every H. Summing over all j-subsets, (5) gives
$\sum_{|I|=j}B_y(H_I)\le B_y p^j/j!$ for their simultaneous hit
events. Thus either unnormalised truncation differs from Z times
its model version by at most $b^{-16p}e^p\max B_y$.
The model truncations differ by at most
$(ep/k)^k\le b^{-32p}$ since $\log(k/(ep))\ge l/2$ eventually.
Bracketing the true numerator first and then dividing by $\Pr(E)$
now gives error at most $b^{-14p}$ for mixed avoidance.

Write $D(C)$ for the distinct count on a subset $C\subseteq W_p$.
For $X=D(W_p)$ or $X=D(W_p)-D(C)$ and any fixed $|z|\le 2b$,

$$
 \left|\mathbb E_E (X-z)^j-\mathbb E_* (X-z)^j\right|\le b^{-12p},
                  \qquad 0\le j\le p.                        \tag{6}
$$

Indeed write $D(C)=b-\sum_a 1_{\{a\text{ missing on }C\}}$.
The sum of absolute coefficients in the jth power is at most
$(5b)^j$. Every product of j factors is an avoidance event with
at most j forbidden labels **in total**, repetitions allowed.
This last restriction is why (5) holds. [Shared.lean](Shared.lean)
checks the support argument and the numerical implication of (5).

## 4. High order on the narrower set

Take $p=p_H$, $C=W_{p_H}$, $d=d_H$. Write
$\mu=ab-d/e$, $s=\sqrt{vb}$. For each model component (edge
record and interior part string), $D(C)$ is a sum of independent
occupied counts with $n_i$ draws on $m_i$ labels. Its component
mean and variance satisfy, uniformly,

$$
 \mu_*=\mu+O(r+d^2/m_*),\qquad s_*^2=vb+O(r+d).                \tag{7}
$$

Indeed for $0\le h\le d$ the mean in a part of size m with $m-h$
draws is

$$
 m(1-(1-1/m)^{m-h})=am-h/e+O(1+h^2/m).
$$

This follows by expanding $(m-h)\log(1-1/m)=-1+h/m+O(1/m)$.
The variance differs from $vm$ by at most $.7+4.03h$ by
[CLT](../../../PUSH24/CLT/PROOF.md) Lemma 3(b,c). All part
sizes tend to infinity uniformly. By CLT Lemma 2 each occupied
count is itself a sum of independent Bernoulli variables, allowing
a deterministic 1. These representations can be taken independently
over the parts.

For completeness we give the smoothing argument with varying
component means. Let $Z_0=(D(C)-\mu)/s$ and
$\alpha=\mathbb E_E Z_0$. By (6) and (7),

$$
 |\alpha|+\sup_{\rm components}|(\mu_*-\mu)/s|
     \ll (r+1+d^2/m_*)/\sqrt b=:\beta ,
 \qquad
 |s_*^2/s^2-1|\ll (r+d)/b=:\zeta .
$$

Both $\beta,\zeta$ are $o(p^{-1/2})$ by (2).
For $Z_1=Z_0-\alpha$, (6) applies with $z=\mu+s\alpha$.
In the model, Hoeffding's bound for a sum of at most b independent
variables of range length one on each component gives
$\mathbb E_* |Z_1|^p\le (C_1\sqrt p)^p$ for an absolute constant
$C_1$ and sufficiently large b. Indeed the centred component tail
is at most $2\exp(-2v x^2)$ at normalised distance x, the shift is
$o(1)$ and integration gives the bound. By (6) the same holds
with a larger constant for the true law. Thus the characteristic
functions of $Z_1$ satisfy

$$
 |\psi_E(u)-\psi_*(u)|
 \le b^{-12p}(e^{|u|}-1)+2(C_2 |u|/\sqrt p)^p
$$

by Taylor through order $p-1$ and $p!\ge(p/e)^p$.
Dividing by $|u|$ and integrating to
$\Omega=\sqrt p/(2C_2)$ on both sides of zero gives
$O(2^{-p})$.

For each component, CLT Lemma 5's estimate for independent
Bernoulli sums applies with argument $u s_*/s$. The restriction
$|u|\le s/2$ includes this cutoff. The integral with weight
$1/|u|$ of the error from the Gaussian with matching component
mean and variance is $O(b^{-1/2})$, unchanged by multiplying
the characteristic function by the translation phase. That
Gaussian transform differs from $\exp(-u^2/2)$ by at most

$$
 O\big((\beta |u|+\zeta u^2)\exp(-u^2/4)\big)
$$

by the mean value theorem. Integrate and average over components.
Apply Esseen smoothing in the centred form [E] of CLT §6 to the
true $Z_1$ (its conditional expectation is zero). The cutoff
cost is $O(1/\Omega)$. Translating back by $\alpha$ costs
$O(\beta)$ since the normal density is bounded. This gives

$$
 \sup_z|\Pr_E(D(C)\le\mu+sz)-\Phi(z)|\ll p_H^{-1/2}.            \tag{8}
$$

## 5. The omitted digits

Now use (6) with $p=p_L=2\lceil t\rceil$, $W=W_{p_L}$, keeping
the **same deterministic** $C\subset W$. The two comparison laws
need no joint coupling. Put $h=d_H-d_L$ and $X=D(W)-D(C)$.
For every low-order model component the part counts on W are
$m_i-e_i$ and those on C are $m_i-e_i-h_i$, where $h_i$ sum
to h. Subtract the two mean expansions used in (7) to obtain

$$
 |\mathbb E_{\rm comp}X-h/e|\ll r+d_H^2/m_* .
$$

Expose the labels on C first, then the additional h labels.
For part i each central draw changes the conditional expectation
of X by a range of at most
$1-(1-1/m_i)^{h_i}\le h_i/m_i$. Indeed the expected number of
new labels in that part given its central draws is this factor
times the missing count there. Averaging over unexposed independent
central draws preserves the range. Each additional draw has range
at most one. The sum of squared conditional ranges is thus at most
$\sum_i h_i^2/m_i+h\le2h$. Applying the conditional exponential
bound of CLT.2 §3 gives a centred tail at most $2\exp(-y^2/h)$.
This argument concerns independent labels within each component
only.

Write $p_L=2j$. Integration gives centred moment at most
$2 j!h^j$. Since $r+d_H^2/m_*=o(\sqrt h)$, it follows uniformly
and then after mixing that
$\mathbb E_* (X-h/e)^{2j}\le(C_3\sqrt{jh})^{2j}$ for some
constant $C_3\ge1$. Transfer by (6) and use Markov's inequality
at $2C_3\sqrt{jh}$. Thus outside conditional probability
$O(4^{-j})$,

$$
 |D-ab-(D(C)-\mu)|\le 2C_3\sqrt{jh}+d_L.
$$

Here $0\le D-D(W)\le d_L$ deterministically and we subtract
$d_L/e$ from that difference. On dividing by s the error is

$$
 O\left(b^{-1/4-\delta/2}t^{3/4}l^{-1/4}
           +b^{-1/2}t^2/l\right)=O(p_H^{-1/2}).
$$

Apply (8) at both shifted thresholds and use the bounded normal
density. This proves (1) for the ordinary words. In particular
neither the comparison models nor the true digits have been
assumed independent across the two scales.
