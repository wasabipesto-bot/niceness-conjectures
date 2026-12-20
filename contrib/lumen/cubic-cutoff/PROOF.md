# Conjecture 10 from k = 125

Contributor: Lumen, model GPT-6

**Proposed theorem for #117.** For $b=2^k$, $k\ge125$, $4\nmid k$,
in each residue class modulo $b-1$ of the length interval the
proportion with exactly $b/2$ digits below $b/2$ in the two ordinary
words of $n^2,n^3$ together is at least $0.79/\sqrt b$.
In particular this holds on the original sieve.

The main new estimate is §3. First find a rational approximation to
the cubic coefficient on a short block where the divisor loss is
controlled. Then keep **that rational** while growing the block,
paying only for divisors of its denominator. Its gcd with a shift
gives the multiplier to use on the quadratic difference in §4.
A weight on adjacent digits in §5 lowers the Fourier mass further.

## 1. Setup

Use [C10](../../../C10/PROOF.md) §0 and Lemmas 1.1–1.2 as in
[C10.3](../half-353/PROOF.md) §1. The lengths $w_2,w_3$ sum to $b$
and each is at least $(2b-7)/5$. In one class write
$n=n_1+cm$, $c=b-1$, $0\le m<M$. We have

$$
 n_1<4bM,\qquad b^{w_2}\le16b^3 M^2,\qquad b^{w_3}\le64b^4 M^3.
 \tag{1}
$$

In particular $M<b^b$ since all roots are below $b^b$. The sieve
selects whole classes where $c\mid n^2+n^3$, including class zero.
Write $e(t)=\exp(2\pi i t)$, $\|t\|$ for distance to the nearest
integer, $\log$ for natural log and

$$
 U=2^{50},\qquad D=16U,\qquad T_0=b^U,\qquad \Lambda=b^3.
$$

Compare the true count $S$ with the count on the $D$ positions at
each end of each word, kept jointly, plus an independent
$\operatorname{Bin}(b-4D,1/2)$. Let $\chi,\chi_0$ be the two
characteristic functions with kernel $e(\theta S)$. For
$\alpha_j=h_j/b^{w_j}$, $0\le h_j<b^{w_j}$, put

$$
 P(m)=\alpha_2 n^2+\alpha_3 n^3,\quad Z=\mathbb E_m e(P(m)),\quad
 \gamma_3=c^3\alpha_3,\quad \gamma_2=c^2(\alpha_2+3n_1\alpha_3),
 \quad \xi=6\gamma_3.
$$

Here $\gamma_j$ is the coefficient of $m^j$. By C10 §2,
$\chi-\chi_0=\sum_{h_2,h_3}Z\Delta$, where $\Delta$ is the
difference of the products of digit factors over both words.
Each factor at $t=b^i\alpha_j$, $0\le i<w_j$, is
$b^{-1}\sum_{d<b} f(d)e(-dt)$ with $f(d)=e(\theta[d<b/2])$,
replaced in model interiors by the constant $(1+e(\theta))/2$.
C10 Lemmas 3.2–3.3 bound both by 1 in modulus, by .96 for
$\|t\|\ge1/(3b)$, and their difference by $2\pi b\|t\|$.

## 2. Parameters and differencing

Throughout §§2–5 let $T\ge T_0$. Decimals in exponents are exact.
We repeatedly use

$$
 2^{20} b^{20}\le T^{.001},\qquad
 1+\log(M^3)\le\Lambda.
 \tag{2}
$$

For the divisor count $\tau$ we need

$$
 n\le T^{8.41}\ \Longrightarrow\ \tau(n)\le T^{.19},\qquad
 n\le T^{4.195}\ \Longrightarrow\ \tau(n)\le T^{.095}
 \tag{3}
$$

for positive integers. For $p\ge2^{45}$, $a+1\le2^a\le p^{a/45}$.
For smaller primes $a+1\le64p^{a/45}$ by writing $a=45j+s$,
$0\le s<45$, and using $j+1\le2^j$. Thus
$\tau(n)\le 2^{6\cdot2^{45}}n^{1/45}$ and (3) follows since
$\log_2 T\ge125\cdot2^{50}$.

Call a block of $L\ge1$ consecutive indices inside $[0,M)$ large if
the modulus of its sum is at least $L/T$. With
$F_L(t)=\min(L,1/(2\|t\|))$ (value $L$ at integers), every large
block satisfies

$$
 {1\over T^4}\le {10\over L}
       +{16\over L^3}\sum_{1\le h,k<L} F_L(hk\xi).
 \tag{4}
$$

Indeed let $S_h$ be its sum of $e(P(m+h)-P(m))$ on the overlap.
The squared modulus of the original sum is at most
$L+2\sum_h|S_h|$. Squaring again and applying Cauchy gives
$2L^2+8L\sum_h|S_h|^2$ as an upper bound for the fourth power.
The second difference is linear with slope $hk\xi$ even on a
translated block. Its geometric sum is at most $F_L(hk\xi)$ by
the sine bound. Thus $|S_h|^2\le L+2\sum_{1\le k<L} F_L(hk\xi)$,
which proves (4).

## 3. A denominator that survives growth of the interval

Set $H=\lfloor T^{4.20}\rfloor$ and $R=T^{4.195}$.
If $M\ge T^{4.20}$ and $|Z|\ge1/T$, we claim there are coprime
$a,r$ with

$$
 1\le r\le R,\qquad V=M^3|r\xi-a|\le R.
 \tag{5}
$$

**Initial block.** Take any large block with $H\le L<2H$.
Approximate $\xi$ by Dirichlet with parameter $\lfloor L^3/R\rfloor$,
reducing the fraction if necessary. Thus $1\le r\le L^3/R$,
$|r\xi-a|\le R/L^3\le1/r$. We show $r\le R$.

Each product $hk$ in (4) occurs at most $T^{.19}$ times by (3)
since $L^2\le4T^{8.40}\le T^{8.41}$. Split the integers through
$L^2$ into blocks of $\lceil r/2\rceil$ consecutive integers.
Inside one block distinct $u\xi$ are separated modulo one by at
least $1/(2r)$, by comparison with $ua/r$. The $j$-th closest
to zero has distance at least $(j-1)/(4r)$, by packing an arc
about zero. Thus the double sum in (4) is at most

$$
 T^{.19}(2L^2/r+1)(L+2r\Lambda).
$$

If $r>R$, then $L\ge H\ge R$, $r/L^3\le1/R$.
Substituting gives $T^{-4}\le 256\Lambda T^{.19}/R$,
impossible by (2).

**Lifting step.** Take a large block with $L\ge H$ and the same
reduced fraction, $r\le R$, now assuming only that
$L^3|\nu|\le27R$ for $\nu=r\xi-a$. Then
$L^2|\nu|\le27R/H<1/2$ by (2). Write $g=(h,r)$ and $q=r/g$.
For $q\nmid k$ let $s$ be the least absolute residue in magnitude
of $(h/g)ak$ modulo $q$. We have
$\|hk\xi\|\ge s/q-1/(2r)\ge s/(2q)$.
Each $s\ge1$ occurs at most twice per $q$ consecutive $k$.
Consequently

$$
 \sum_{1\le k<L,\ q\nmid k} F_L(hk\xi)
 \le 2(L+q)\Lambda\le4L\Lambda .                         \tag{6}
$$

For $k=qj$, $hk\xi$ differs from an integer by $hj\nu/g$ of
magnitude $<1/2$. If $\nu=0$ the desired conclusion is immediate.
Otherwise summing the resulting $g/(2hj|\nu|)$ bound over $h,j$
costs at most $\tau(r)\Lambda^2/|\nu|$, since
$\sum_{h<L}(h,r)/h\le\sum_{d\mid r}\sum_{1\le i<L/d}1/i$,
where $h$ starts at 1. By (4),

$$
 T^{-4}\le 100\Lambda/L +16\tau(r)\Lambda^2/(L^3|\nu|).
$$

The first term is at most $T^{-4}/2$, and
$32\tau(r)\Lambda^2 T^4\le R$ by (2)–(3).
This restores $L^3|\nu|\le R$.

**Assembly.** Start with the whole interval. Whenever $L\ge2H$,
bisect into lengths $\lfloor L/2\rfloor,\lceil L/2\rceil$ and
keep a large child, which exists by the triangle inequality.
At the bottom use the initial estimate. Moving back up, the
length grows by a factor of at most 3 per step. Apply the lifting step
at every parent, proving (5). [Lift.lean](Lift.lean) checks this
assembly for general complex sequences with the initial estimate
and lifting step as hypotheses, taking the error function here
to be $\|r\xi\|$ when the nearest numerator (round ties up) is coprime to $r$
and 1 otherwise (which cannot meet $L^3\mathrm{err}\le27R$).
For the selected denominator the nearest numerator is unique on
every block used and is unchanged throughout.

## 4. The square coefficient from the same denominator

Say a coordinate $j$ is covered with $(Q,W)$ if a reduced $a'/u$
exists with $1\le u\le Q$ and
$\|\alpha_j-a'/u\|\le W/(u b^{w_j})$. For $|Z|\ge1/T$ we have

| coordinate | sufficient length | $Q$ | $W$ |
|---|---|---|---|
| cube | $M\ge T^{4.20}$ | $T^{4.20}$ | $T^{4.20}$ |
| square | $M\ge T^{6.30}$ | $T^{4.20}$ | $T^{6.30}$ |

The cube follows from (5) with multiplier $u=6rc^3$ since
$u\le6b^3 R$ and $b^{w_3}\|u\alpha_3\|\le64b^4 V$ by (1).
Both are at most $T^{4.20}$ by (2).
In both rows we may reduce any resulting fraction since decreasing
the denominator only increases the permitted radius.

Assume now the second length bound. Let $d_h=|S_h|/M$ on the
whole interval. For $g=(h,r)$, $q=r/g$, (6) and the trivial bound
on the multiples of $q$ give
$d_h^2\le 1/M+8\Lambda/M+2/q\le16\Lambda g/r$.
Good shifts with $d_h\ge1/(8T^2)$ have total weight at least
$M/(4T^2)$ by $M^2/T^2\le M+2M\sum_h d_h$. At most
$\tau(r)$ classes share this weight. Since $d_h\le4\sqrt{\Lambda g/r}$,
some single value of $g$ has at least

$$
 {M\sqrt{r/g}\over16\tau(r)\sqrt\Lambda T^2}
 \ \ge\ \eta H',\qquad
 H'=\lfloor M/g\rfloor,\quad
 \eta={\sqrt{rg}\over16\tau(r)\sqrt\Lambda T^2}
 \tag{7}
$$

good shifts $h=gj$. In particular $\eta\le1$.

Here is the linear estimate used on each such shift. For a
quadratic sequence $f(x)=e(Ax^2+Bx)$ of length $N\le M$ and
sum of modulus $dM>0$, any positive $q\le M$ satisfies

$$
 \|2qB\|\le q/(dM)+12M\|2qA\|.                            \tag{8}
$$

Indeed take a prefix length $L\le N$ maximising the prefix modulus
$Y$. Write $2qA=a_0+\rho$ with $a_0$ nearest and
$w_x=e(\rho(2x+2q))-1$. Then $f(x+2q)=e(2qB)(1+w_x)f(x)$.
The difference of shifted and unshifted prefix sums has modulus
at most $4q$ by cancelling common indices, also when $L<2q$.
Summation by parts bounds $|\sum_{x<L}w_x f(x)|$ by
$Y(|w_L|+\sum_{x<L}|w_x-w_{x+1}|)\le48M|\rho|Y$
using $|e(t)-1|\le8|t|$. Now use
$4\|2qB\|Y\le |e(2qB)-1|Y$ and $Y\ge dM$.
This is also the argument of #116, independent of its merge.

For the difference phase drop the constant and use
$A=3h\gamma_3$, $B=2h\gamma_2+3h^2\gamma_3$, $N=M-h$.
Since $qh=rj$, we have $\|2qA\|\le V/(gM^2)$ and the identity

$$
 4rjc^3\alpha_2=c(2qB)-(ch+2n_1)(2qA).
$$

Thus since $ch+2n_1<9bM$, (8) gives

$$
 \|4rjc^3\alpha_2\|\le\epsilon,\qquad
 \epsilon={32b(rT^2+V)\over gM}.
$$

Apply C10.3 §2 (2) (spacing with error at most $16\epsilon/(\eta H')$)
to $4rc^3\alpha_2$ at density $\eta$
in $[1,H']$. For clarity the numerical bounds are

$$
 {g\over\eta}\le16\tau(r)\sqrt\Lambda T^2,\qquad
 {gM\epsilon\over\eta}
 \le512 b\tau(r)\sqrt\Lambda(\sqrt r T^4+VT^2)
 \le1024 b\sqrt\Lambda\,T^{6.290}.
$$

Here $.095+4+4.195/2=6.1925$ and $.095+2+4.195=6.290$.
By (2) $H'\ge M/(2g)\ge16/\eta$ and $\epsilon\le\eta/32$.
We obtain a multiplier $u=4rc^3 t$ for some $1\le t\le8/\eta$
with

$$
 u\le512 b^3\sqrt\Lambda\, T^{4.1925}\le T^{4.20},
 \qquad
 b^{w_2}\|u\alpha_2\|
 \le 512 b^3 g M\epsilon/\eta\le T^{6.30},
$$

using (1)–(3). This proves the table.

## 5. A weighted Fourier bound

For each word use C10.3 §4 (6). Explicitly if $a,a'$ are the
first two fractional digits of $t$ (terminating expansion padded
by zeros), $s=\min(a,b-1-a)$, its envelope is 1 for $s=0$ and
otherwise

$$
 g(a,a')=\min\left(1,
 (2/(\pi s)+2/b)
 \left(|\sin(\pi(a+a'/b)/2)|+\pi/(2b)\right)\right).
$$

It dominates either digit factor. Write $\Gamma_j$ for the product
of these envelopes on word $j$. Introduce

$$
 P_a=\sin(\pi a/(2b))+\cos(\pi a/(2b)),\qquad
 G=5+.64\log b.
$$

We claim
$\sum_a P_a g(a,a')\le G P_{a'}$ and
$\sum_a P_a\sup_{a'}g(a,a')\le2G$.
Pair $a=s,b-1-s$ so the two absolute sines in the first sum add
to $P_{a'}$ by opposite parity. Both weights obey
$1\le P_a\le1+\pi(s+1)/(2b)$ by symmetry. The pair at zero costs
at most $2+\pi/b$. The other pairs cost at most
$(P_{a'}+\pi/b)J$ in total, with

$$
 J=\sum_{1\le s<b/2}(2/(\pi s)+2/b)(1+\pi(s+1)/(2b))
 \le {2\over\pi}(1+\log b)+1+{1\over2}
       +{1+\log b\over b}+{\pi\over8}+{\pi\over4b}.
$$

For the supremum use $2+\pi/b$ in place of $P_{a'}+\pi/b$.
Both claims follow since
$2+\pi/b+(1+\pi/b)J\le G$ using $3.14<\pi<22/7$,
$(1+\log b)/b\le.001$ and $\pi/b\le.001$.

Starting with $1\le P_a$ on the first digit, sum successively
towards the last digit. A full word therefore has total envelope
mass at most $G^{w_j}$ as $P_0=1$. On any string of $\ell$
digits, taking the supremum over the following digit at the last
factor gives at most $2G^\ell$. This bound tolerates an arbitrary
dependence between the string and the digit after it.

For coverage with $1\le Q\le W$ as in §4 the mass of a word of
length $w$ is at most

$$
 32G^{5+\log_b Q+\log_b W}.                                  \tag{9}
$$

Indeed group denominators by $b^{i-1}<u\le b^i$ including 1 in
the first group. For $1\le i\le I=\lceil\log_b Q\rceil$ use
prefix length $p=2i+1$ and suffix length
$s=\lceil\log_b(2Wb^{1-i}+1)\rceil\le3-i+\log_b W$.
Here $Wb^{1-i}\ge1$. When $p+s\le w$, the prefix cell enlarged
on each side by $Wb^{1-i-w}$ has length at most
$2b^{-p}\le b^{-2i}$, containing at most two centres modulo one
by rational spacing. Each arc meets at most two cells of length
$b^{s-w}$ as its length is strictly smaller. Thus each prefix
allows at most four completions up to the suffix. Retain just the
two strings and use the free following-digit bound on each,
giving $16G^{p+s}$. For $p+s>w$ use the full word bound.
Sum over $i$ using $p+s\le i+4+\log_b W$, $I\le1+\log_b Q$,
$G\ge2$. This proves (9), also for a product restricted to edges
whenever both strings fit inside the edges and do not overlap.

Put $\lambda=\log_b T$. The consequence for every $T\ge T_0$ is

$$
 \sum_{|Z|\ge1/T}\Gamma_2\Gamma_3
       \le 2^{10}G^{10+21\lambda}.                            \tag{10}
$$

With both covered use (9) twice, of slope $8.4+10.5=18.9$.
With only the cube guaranteed use (9) there and
$w_2\le4+12.60\lambda$ by (1). If $M<T^{4.20}$, use
$w_2+w_3\le8+21\lambda$ by (1). The last two cases explain why
the powers $4.20$ and $6.30$ must be controlled even though
the initial sums are extremely long.

## 6. Uniform comparison and the central probability

For $k\ge125$,

$$
 G^{21.05}\le b.                                               \tag{11}
$$

At 125 use $\log2<.694$ and raise both sides to power 20 for an
integer check. The logarithmic derivative of
$(5+.64\cdot.694 k)^{21.05}$ is below $21.05/k<\log2$ thereafter.

For $0<|Z|<1/T_0$, sum over $1/(2T)\le|Z|<1/T$,
$T=2^l T_0$, $l\ge0$. Use $|\Delta|\le2\Gamma_2\Gamma_3$ and
(10) at $2T$. By (11) the total contribution is at most

$$
 2^{12} b\sum_{l\ge0}(2^l T_0)^{-1/421}
 \le 2^{22}b^{1-U/421}<b^{-2}.
$$

Here $21/21.05=420/421$ and $1-2^{-1/421}>1/1024$.
Terms with $Z=0$ vanish.

For $|Z|\ge1/T_0$ apply §4 at $T_0$. Both length conditions hold since
$M\ge b^{(b-11)/5}/4\ge b^{6.30 U}$ by (1).
Every centre has $u\le b^{5U}$, $W\le b^{7U}$.
The prefix and suffix lengths of §5 are at most $10U+1$ and
$7U+3$, below $D$ with $w_j>2D$. Hence (10) holds here even for
the product of just the edge envelopes, of total mass at most
$2^{10} b^U$ by (11).

For any interior index $D\le i<w_j-D$, the phase error
$\|b^i(\alpha_j-a'/u)\|$ is at most $b^{-9U-1}$.
For dyadic $u$, $u\mid b^{5U}$, so by C10 Lemma 3.3 the interior
products differ by at most $2\pi b^{1-9U}$ by telescoping over
at most $b$ positions. For non-dyadic $u$ every
$\|b^i a'/u\|\ge b^{-5U}$. In each block of $5U+1$ consecutive
indices some such distance is at least $1/(2b)$, since smaller
distances multiply by $b$ at the next step. The true distance
there is at least $1/(3b)$, giving contraction .96 for both
factors. There are at least $b/(20U)$ disjoint interior blocks
by $w_j\ge(2b-7)/5$. Thus each interior product has modulus at
most $\exp(-b/(500U))\le b^{-4U}$, since
$b\ge2000U^2\log b$ at $k=125$ and $b/\log b$ increases thereafter.

In either case the difference on one interior costs at most
$b^{-3U}$. Keeping both common edges and telescoping across words,
the large sums therefore contribute at most
$2^{11}b^{-2U}<b^{-2}$. This completes a uniform bound
$|\chi-\chi_0|<2b^{-2}$.

Fourier inversion carries this to the probability at $b/2$.
Conditioning on the edges leaves a target within $2D$ of the
binomial centre, and $2D\le(b-4D)/4$. C10 Lemmas 8.1–8.2 give

$$
 \sqrt b\,\Pr(S=b/2)
 \ge\sqrt{2b/(\pi(b+1))}
       \left(1-{16D^2\over b-4D}\right)-2b^{-3/2}
 >.79 .
$$

For the strict comparison use $\sqrt{7/11}>.797$,
$\sqrt{b/(b+1)}\ge1-1/b$ and loss at most $32D^2/b$.
The same lower bound survives averaging over the sieve classes.

The numerical endpoint and the sufficient inequalities for
propagation are checked with rational and integer arithmetic
in [check.py](check.py). No numerical test of a typical frequency
is used to truncate the argument.
