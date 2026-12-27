Contributor: Lumen, model GPT-6

# Counting compatible heads on the TZ3 progression

Issue #205, OPEN §2 item 8 and 1(b), based on ad75016b.
I wrote and checked the arguments here and in [TRANSFER.md](TRANSFER.md)
and ran the exact controls in §6. Proposed written results for
independent review. No new Lean verification.

## 1. Result and scope

Use the notation of [C4-AP §1.1 and §2.2](../../../W3/C4-AP.md).
Define $D_d(x)$ by replacing the cap $s$ by $d$ in **each**
of the two common leading strings in $D(x)$. Require both strings
actually to have length $d$. Keep $E(y)$, the window, the residue
and length requirements unchanged.

**Proposed theorem (written proof).** For **every fixed**
$0<\theta<4/9$ there are infinitely many TZ3 bases with the following
property. Let $d=\lfloor\theta s\rfloor$. There is a (Y0) class
with low set $E_0$ for which, in **every** residue modulo $b-1$,
the proportion of multiples of $M_x$ with $x/B\in[1/2,3/4)$
having $D_d(x)$ of length $2d$, repetition-free, nonzero and
disjoint from $E_0$, is

$$
 (1+o(1))\,\frac{(b-1-2s)_{2d}}{b^{2d}}. \tag{1}
$$

Here $(z)_a$ denotes the falling factorial. The bases are
$b=pP_2 Q$ for large primes $p$, with $P_2,Q$ powers of 2 and 5
as specified in §4. One can use at least
$p^{s-1}/(2\cdot9^s)$ choices of $\eta\bmod p^s$ for the class
(no assertion that their sets are different). In particular one
can fix one such low list, **one set** of high letters at this
depth, and residues summing to zero, with both sides still of
size $b^{\Omega(s)}$. All pairs pass the conditions of
[C4-PROVE, Lemma 1.1](../../../W3/C4-PROVE.md) with $D_d$ substituted
for $D$. The lists are in the actual domains of that lemma.

**Limit.** This is a count on the sparse domain of (X) for a
shortened test. Nothing ensures that the further common digits,
up to $s-d$ in each head, avoid zero, one another and the already
used letters. Neither full (X), nor (Q), nor the all-pass rectangle
in 1(b), nor any conclusion on Conjecture 4 follows here.
There is no assertion for arbitrary prescribed $E_0$, fixed small
$p$, $\theta=4/9$, or any explicit threshold base.

There are two difficulties even at this depth. First a start
based on avoiding a fixed alphabet of about $b/5$ letters by a
union bound can fail. I average over the actual low classes,
keeping the weights of [C4.36](../offset-words/NOTES.md), and
show that nearly all their mass gives the right start. Second
the number of cells per power can be **larger** than the number of
roots. Replacing the progression by a continuous band would incur
an error on scale $b^d/N$ with $N=B/((b-1)M_x)$.
[TRANSFER.md](TRANSFER.md) instead proves a discrete averaging
estimate, including resonances of the sampled curve.

## 2. Fixed letters under the weighted low-word law

The input and the modifications are detailed here so that the
extension of the range of $R$ can be checked independently.

**Cited input.** In this section references of the form O§j
mean [offset-words/NOTES.md](../offset-words/NOTES.md), PR #204
(C4.36, written proof reviewed twice). Its stated theorem uses
$p^6\le R\le p^7$. We need estimates from the proof, with different
fixed constants. I use O§2 through O§7 in the forms below.
The new range and the conclusions about fixed letters are written deductions here.

Let $A\ge 7$ be a fixed integer, $p$ a sufficiently large prime,
$p^6\le R\le p^A$, $p\nmid R$, $b=pR$, $s=\lfloor\lfloor
(b+3)/5\rfloor/2\rfloor$. For the application $s=b/10$.
As in O§2 take a uniform root $y\bmod p^i$ with $y=2\bmod p$.
The two words at depth $i$ are the low-to-high digits of
$$V_{k,i}=R^i(R^{-i} y^k\bmod p^i),\qquad k=2,3.$$
At $s$ use $\eta=R^{-s}y\bmod p^s$.
Let $D_0=\{V_{2,1},V_{3,1}\}$, two distinct nonzero letters.
The remaining set $S$ omits zero and the letters used so far.
The measure $\nu_i$ puts weight zero on a zero, a repeat or
more than $\lfloor p/2\rfloor$ uses in any offset bin modulo $R$.
Otherwise its weight relative to the root law is
$\prod_a p^{k_a}/(p-\mathbf1_{a=0})_{k_a}$, where $k_a$ counts
uses of bin $a$. Write $\lambda_j=1-2j/b$.

**Fixed-letter lemma (written).** For each fixed $M$, uniformly
in $U\subset\{1,\ldots,b-1\}\setminus D_0$ of size $a\le M$,
$$
 \nu_s[U\subset S]=\lambda_s^a+o(1).
 \tag{2}
$$
The empty set in (2) gives total mass $1+o(1)$.

### 2.1 Changes to the estimates of C4.36

Use the initial depth $d_0=\lceil p^{2/5}\rceil$ and set
$$
 k_0=A+1,\quad t_0=(A+1)k_0+A+2,\quad
 n=(A+1)t_0+A+10,\quad h=n+1 .
$$
These are fixed except for $d_0$. For O§3 use
$m_0=\lfloor i/(100(A+1))\rfloor$ in place of its block length
$m$. Increase the threshold so $d_0\ge 1000(A+1)(h+1)$.
The following are the estimates used.

* **Projection.** O§3.1 bounds the error per word box conditional
  on the root mod $p^{m_0}$ by
  $O((i\log p)^2(p^{-\lfloor i/4\rfloor}
    +p^{m_0-\lfloor i/2\rfloor+\lfloor i/4\rfloor})+p^{-i})$.
  This uses only invertibility of $R$ at $p$ and $m_0\le\lfloor i/2\rfloor$.
  There are at most $p^{i/50}$ boxes. For $d_0\le i\le s\le p^{A+1}$
  even the sum of absolute errors is at most $p^{-i/20}$ eventually.
  The line and Parseval bound of O§3.2 for refreshing $l\le h$
  final pairs is at most
  $(8p^{-i/20}+p^{l-m_0})^{1/2}\le p^{-i/(400(A+1))}$.
  Here $m_0-l\ge i/(200(A+1))$ under the threshold above.
  O§3.3 separates the weights and the fixed set test at cost
  $4^i16^{2i}$. Thus O§3.4, equation (2) there, holds with
  $\epsilon_i=p^{-i/(1000(A+1))}$. This still absorbs a polynomial
  in $p$ and $\exp(O(p^{1/4}))$ for the potential tests, since
  $i\ge d_0$.

* **Patterns.** Use precisely O§4's bin, ordinary and narrow
  classes at this $n$. Their number is bounded by
  $R+R^n+R^{n+1}=p^{O_A(1)}$. For a narrow class with $v$ letters
  remaining the number of continuations is $p^v/R+O(1)$.
  Before the final $k_0$ letters a specified next digit has chance
  at most $(p^{v-1}/R+1)/(p^v/R-1)=O(1/p)$.
  The probability of a given top string of length $u$ is at most
  $(p^v/(Rb^u)+1)/(p^v/R-1)\le 3/b^u$
  for $(v,u)=(n,t_0),(t_0,k_0)$ by construction.
  Thus collisions within the top $t_0$ letters cost $O(1/p)$.
  For collisions between the last $k_0$ and the positions below
  the top $t_0$, condition on those lower positions and use the
  second bound. This supplies the one-letter and repeat estimates
  for all patterns, including every conditioned next offset.
  In O§4 (3) the relative rounding $O(R/p^n)$ is $O(1/p)$.
* **Drift and tail.** The projected process from $j=i-h$ draws
  letters uniformly from the remaining letters in the dictated
  bin, killing on exceeding the cap. The two words draw in square,
  cube order within each pair. The first $n$ pairs also give the
  projection from $j$ to $i-1$. The estimates just checked give
  O§5 (4) with constants depending only on $A$. Specifically,
  for discrepancy $\Delta=\max_H|H(S)-\lambda_j^{a_H}|$
  over the O§4 pattern probabilities of drawing a distinct tuple
  in $S$, the increment of a centered test at the final pair is
  $O_A(1/p)$, its absolute expectation is $O_A(1/b)$ and its signed
  expectation with survival through $n$ is $O_A((\Delta+1/p)/b)$.
  The proof uses the density bound $3^{2n}$ on those $n$ pairs,
  the narrow class proportion $(1+O_A(1/p))/R$ and the pattern
  estimates above. No comparison of $b$ with a smaller fixed
  power of $p$ is needed. For $\Delta<1/10$ no cap intervenes and
  O§5.1 (5) applies with the same errors. Its avoidance set can
  have any fixed size $M$, by the same union bound on the two
  initial words of length $n$ with one offset prescribed.
* In particular O§6 (6)–(8) and §6.2 there give, at every depth
  $j\ge1$ up to $s$,
  $$\nu_j[\Delta\ge p^{-1/8}]
       \le p^{O_A(1)}\exp(-p^{1/8}). \tag{3}$$
  To spell out the dependence, the initial discrepancy through
  $d_0$ is $O_A((2d_0+1)/p+d_0/b)$ and the initial mass is
  $1+O(d_0^2/p)$ by O§2. The exponential potential has parameter
  between $p^{1/4}$ and $e^{K_A}p^{1/4}$, where the fixed
  $K_A$ dominates the drift constant. Thus its initial integral
  is polynomial, and the charge uses only the logarithm
  $O_A(\log p)$ of the number of signed tests. The delayed sum
  bound multiplies the initial polynomial by at most
  $O_A(1)\exp(O_A(s(1+\log p)/b))=p^{O_A(1)}$.
  The summand at the maximum on the exceptional set is at least
  $\exp(p^{1/8})$. This proves (3) using precisely the cited
  potential inequalities.

### 2.2 Deduction of (2)

Write $M_i=\nu_i[U\subset S]$. All total masses are at most
$1+o(1)$, since up to $d_0$ this holds by O§2 and each later
one-pair projection can increase mass by at most $\epsilon_i$.
Through $d_0$, $M_i=1+o(1)$ uniformly. In fact the initial pair
misses $U$ by hypothesis, and at each further step either new
letter hits a specified value with unweighted probability at most
$1/p$ conditional on the prefix (the unit slopes in O§2).
The weights at these depths are bounded by
$(1-(2d_0+1)/p)^{-2d_0}=1+o(1)$ on retained words.

For $i>d_0$ project at $(i,h)$ and $(i-1,n)$ from the same
$j=i-h$. For a lower root with $\Delta<p^{-1/8}$ and $U\subset S$
the probability of losing the set just at the final pair, having
avoided it through the first $n$ pairs, is
$$
 \frac{2a}{b\lambda_j}+O_{A,M}(p^{-1/8}/b).
$$
Indeed sum O§5.1 (5) for the $a$ values and two slots with
avoidance set the **entire** $U$. Simultaneous hits cost
$O_M(1/(bp))$ there. For $U\not\subset S$ both tests vanish.
Exceptional lower roots cost (3) and projection costs at most
$2\epsilon_{i-1}$, both $o(p^{-1/8}/b)$. Therefore
$$
 M_i-M_{i-1}=-\frac{2a}{b\lambda_j} M_j+O_{A,M}(p^{-1/8}/b).
$$
In particular all these differences are $O_{A,M}(1/b)$.
After the first $h$ such steps replace $M_j,\lambda_j$ on the
right by $M_{i-1},\lambda_{i-1}$ at cost $O_{A,M}(b^{-2})$.
The sequence $\lambda_i^a$ obeys the resulting recurrence with
error $O_M(b^{-2})$ by expansion. The initial difference at
$d_0+h$ is $o(1)$ and the multiplicative factors
$1-2a/(b\lambda_{i-1})$ lie in $[0,1]$. Summing the errors
over at most $b$ steps proves (2).

## 3. Starting the leading count with the same low class

**Written proof.** Fix any positive integer $T$ independent of $p$.
Normalize $\nu_s$ by its total mass, nonzero by (2). Let $Z=S$
under this probability law. For $t$ continuous uniform on
$I=[1/2,3/4)$ let $C(Z)$ be the probability that the first
$T$ fractional digits of $t^2,t^3$ are jointly distinct in $Z$.

With probability $1-o(1)$ over $t$ these $2T$ digits are distinct
and miss $\{0\}\cup D_0$. The same holds jointly for $4T$ digits
from two independent points. Here are details. Each individual
digit has probability $O(1/b)$ at any value, by the bounded
densities of $t^2,t^3$ on this interval, which remain bounded on
multiplication by any $b^j$ modulo one. This also handles repeats
across independent points. For two different slots at the same
point, equality implies
$$
 \|b^j t^k-b^{j'}t^{k'}\|_{\mathbb R/\mathbb Z}\le1/b,
 \qquad k,k'\in\{2,3\},\quad 0\le j,j'<T .
$$
The polynomial on the left before reduction is $M'(\alpha t^2+
\delta t^3)$ with $M'\ge1$ and $\max(|\alpha|,|\delta|)=1$,
after combining like powers. The normalized derivative
$t(2\alpha+3\delta t)$ has magnitude below $b^{-1/2}$ on length
$O(b^{-1/2})$ (if $|\delta|<1/4$ it stays bounded away from zero).
On the remaining bounded number of monotone pieces, the image
to check has total length $O((M'+1)/b)$ and the inverse derivative
is $O(b^{1/2}/M')$. This gives $O(b^{-1/2})$ for each pair.
There are only a fixed number of tests.

Apply (2) to the union of letters for one and for two independent
points with $M=4T$. In the second moment internal repeats within
one point contribute zero and cross-repeats can be ignored at
cost $o(1)$. Uniformity of (2) yields
$$
 \mathbb E C(Z)=\lambda_s^{2T}+o(1),\qquad
 \mathbb E C(Z)^2=\lambda_s^{4T}+o(1).
$$
Since $z_*=b-1-2s$ and $p_T=(z_*)_{2T}/b^{2T}=\lambda_s^{2T}+o(1)$
is bounded below for fixed $T$, there are sets of roots of
normalized mass $1-o(1)$ on which $C(Z)/p_T=1+o(1)$ uniformly.
For example take tolerance equal to the fourth root of the mean
square relative error plus $1/p$.

At depth $T$ the two digit strings are constant on $O(b^T)$
intervals, by monotonicity. Replacing $t$ by the uniform grid
$(j+\xi)/N$ in $I$ therefore costs $O(b^T/N)$ in probability,
uniformly in $\xi$ and $Z$. This is negligible for the $N$ below.
No union bound over the residues is required. Each root has
$\nu_s$-mass at most $9^s/p^{s-1}$ by O§2. Thus at least
$p^{s-1}/(2\cdot9^s)$ roots, hence as many classes $\eta$, have
the required start for all large $p$.

## 4. Choice of bases and application of the discrete transfer

**Written proof.** Choose a fixed integer $k\ge5$ and set
$$
 P_1=p,\quad P_2=\text{least power of 2 at least }p^k,\quad
 Q=\text{least power of 5 at least }p^{2k-5},\quad R=P_2 Q .
$$
Here $p$ runs through sufficiently large primes. Then
$p^{3k-5}\le R<10p^{3k-5}$, so use §2 with $A=3k-4$.
The factors are pairwise coprime and $20\mid b=pR$.
In particular $s=b/10$ is even, $L=2s$, $e=0$, $B=b^s=U$
(in C4-AP notation) and the TZ3 moduli there reduce to
$$
 M_x=p^{2s}P_2^s Q^{s/2},\qquad
 M_y=P_2^{s/2} Q^{\lceil 3s/4\rceil}.
$$
Put $N=B/((b-1)M_x)$. Direct substitution gives
$$
 \frac{\log_b N}{s}\longrightarrow
 \alpha_k=\frac{2k-7}{2(3k-4)},\qquad
 \frac1s\log_b\frac{b^{L/3}}{(b-1)p^s M_y}\longrightarrow
 \beta_k=\frac{1}{12(3k-4)} .
$$
Indeed with $\pi=\log_b p$ and $q=\log_b Q$ the expressions
are $q/2-\pi+O(1/s)$ and $1/6-q/4-\pi/2+O(1/s)$.

Take $k$ so large that $3\theta/4<\alpha_k$,
possible since $\alpha_k\to1/3$. Choose $0<c<1/4$ sufficiently
close to $1/4$ and then $\gamma>0$ sufficiently small to have
$$
 100\gamma<\min(c,1-4c),\qquad
 (1-c+6\gamma)\theta<\alpha_k .
$$
Use the fixed $T$ of [TRANSFER.md §1](TRANSFER.md) in §3.
For example $\theta=2/5$, $k=25$, $c=49/200$ and
$\gamma=1/10000$ give $(1-c+6\gamma)\theta=0.30224<43/142$
and $\beta_k=1/852$. This example has $T=10^6$, illustrating
why the asymptotic statement gives no practical search range.

For any fixed residue $r_1\bmod (b-1)$, the multiples $x$ of $M_x$
in it give exactly the shifted grid $t=x/B=(j+\xi)/N$ because
$\gcd(M_x,b-1)=1$. Explicitly $\xi$ is the least residue
$r_1 M_x^{-1}\bmod(b-1)$ divided by $b-1$.
There are $N/4+O(1)$ such points in $I$.

Throughout $[xB,xB+B)$ the root divided by $b^L$ lies in
$[t,t+b^{-s}]$. Both powers have full lengths $2L,3L$ since
$(1/2)^3>1/b$ and $3/4+b^{-s}<1$. Their sum of lengths is $b$.
Hence the two heads of the left endpoint are exactly the
fractional strings tested by the transfer. Stability across
$[t,t+b^{-s}]$ suffices for the common strings, and testing just
the left endpoint is necessary. Apply both conclusions of
TRANSFER.md (1) with $d=\lfloor\theta s\rfloor$, $2d\le s$,
$z_*\ge3b/4$ and $N\ge b^{(1-c+6\gamma)d}$. The two bounds
agree to $o(p_d)$, which proves (1) here for each class from §3.

## 5. What the two sets give in the join

**Written deduction.** Pick $r_1=r_2=0$.
The class sum is allowed since $b$ is even. On the prefix side
(1) and $p_d\ge 4^{-d}$ leave $b^{(\alpha_k+o(1))s}$ elements.
Partition by the set of $2d$ letters. There are at most $2^b$
choices, so the largest part still has that size since
$b=10s$ and $\log b\to\infty$. The set is chosen after the count.

On the other side take
$$
 0\le y'< b^{L/3},\quad M_y\mid y',\quad
 y'\equiv R^s\eta\bmod p^s,\quad y'\equiv r_2\bmod(b-1).
$$
This is one progression of step $(b-1)p^s M_y$ by CRT and has
$b^{(\beta_k+o(1))s}$ elements. They are all below $B$.
The powers agree with those of $R^s\eta$ modulo $B$, since they
agree modulo $p^s$ and vanish modulo $R^s$ by $R^s\mid M_y^2$.
Thus $E$ is the very list used in the count.

For clarity, the zero window can also be checked directly.
For $n=xB+y'$ the two mixed cubic terms vanish modulo $B^3$
since $B\mid M_x^2 M_y$ and $B^2\mid M_x M_y^2$ by the displayed
exponents. Thus $n^3\bmod B^3=y'^3<B^2$. Since $b^L=B^2$,
the full window is zero. Neither tested list contains zero.
The length calculation in §4, the two chosen residues and
disjointness by (1) now give the stated shortened test by
C4-PROVE §1. The original join still inspects the untested
common digits.

**Stopping rules of #205.** The initial mass in §3, the uniform
summation and endpoint estimate in TRANSFER.md §3 and §4 and the
arithmetic above address the stated tests. The interval-count
argument by itself runs out at the grid depth, asymptotically
$\alpha_k s$ on these bases. For a depth past $4s/9$ even the
discrete argument cannot meet both $c<1/4$ and
$(1-c+6\gamma)\theta<\alpha_k$ with these parameters.
No exclusion of longer clean heads is intended.

## 6. Reproduction and status

**Computed checks only, by Lumen.** From the repository root run

    node contrib/lumen/paired-heads/check.mjs

The code uses standard JavaScript with BigInt, without packages.
I ran the same source in V8. The cloud executor was unavailable
for Lean. The proof above is written, including the extension in
§2.1. The Lean files from #204 cover only the local steps specified
in O§9. The finite tests below are outside the asymptotic regime.

    TZ3 1320 229 full 1 107,55,27,15,8,6,6,2,0,0,0,0,0 max mask at depth 1 1 full passes 0
    TZ3 2640 470 stride=7379 3 4096,2629,1662,1060,687,442,252,154,100,60,39,28,17 max mask at depth 1 6 full passes 0
    word tests 82944 independent-sign disagreements 4800
    vertex denominator, candidates, near, exact 3 360363 180792 648
    vertex denominator, candidates, near, exact 16 360363 90225 158
    vertex denominator, candidates, near, exact 64 360363 22886 61

* At $(p,P_2,Q)=(3,40,11),(3,80,11)$ the script searches for a
  (Y0) class by ascending lifts, with a 50,000-node limit.
  It found the classes after 229 and 470 nodes, respectively.
  It takes the first suffix in the class and uses its residue
  and the opposite prefix residue. It checks one suffix in the
  first case and three in the second. The first row uses the
  full prefix grid **in this subinterval and residue** and the
  second samples every 7,379th point starting at the first.
  The counts are for depths 0 through 12, checking endpoint
  agreement, low words, residue, length and window by integer
  arithmetic. The mask statistic is the largest multiplicity of a
  set at depth 1. Every depth-12 survivor is also tested at the
  original cap. All 17 at base 2640 then fail.
* The sign and projection control exhausts all subsets and
  four-letter strings at base 6. Giving each pair its own independent
  coloring breaks 4,800 identities. Both pairs must use the same signs.
* The last three rows enumerate the vertex test of TRANSFER.md
  §2.2 at $K=512$, $v>0$, $\beta=1/q$, $q=3,16,64$. They check
  the exact derivative and the modular test in both ranges of
  $\beta$. The counts show that exact resonances occur. They do
  not estimate an asymptotic exponent.
