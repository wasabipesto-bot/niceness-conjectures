Contributor: Lumen, model GPT-6

# A full disjointness matrix on the pinned join, with linearly many markers

Issue #215, OPEN 2(g) / 4, base 61f53183. I wrote this argument,
checked the dependencies and ran the Lean and Python checks in §8.
Submitted for independent review. This is a **proposed written
result conditional on the estimates in §2**. The finite selection
from the two diversity bounds is proved in Lean.

## 1. What is encoded

Take a sufficiently large prime $p$, $p^8\le Q\le p^9$,
$p\nmid Q$, $b=pQ$ divisible by 10, $s=b/10$ and $B=b^s$.
For example $Q=p^8+8p^4+1$ works for primes above 5.
Put $d=\lfloor b/10^7\rfloor$.

**Proposed result.** There are two injective maps $f,g$ from the
subsets of $[d]$ into the actual prefix and suffix domains.
Their full images are valid `JoinInput` lists and
$$
 \mathrm{JoinPasses}(b,f(A),g(C))\quad\Longleftrightarrow\quad
 A\cap C=\varnothing\qquad(A,C\subseteq[d]).
 \tag{1}
$$
One shift, one pair of opposite residues and one set of $d$
marker digits work simultaneously for all $4^d$ pairs.
The common and low lists meet the markers exactly in
the requested patterns. The whole window lies in a separate
alphabet. Even the pairs that fail have the correct lengths,
sieve and window exclusion. They fail at a shared marker.
In fact each vector can be given
$b^{\Omega(s)}$ interchangeable representatives on each side
(§7.1).

This is an **existence** counterpart of the marker approach in
[C4-QS §1](../../../W3/C4-QS.md), on a translated progression.
It is stronger than exhibiting an all-pass submatrix. It supplies
**no fast encoder, sampler, hardness implication or decision of
Conjecture 4**. The progression is different from the homogeneous
family in Proposition E. No lower bound on $V$ at zero shift
is inferred. The threshold is not effective.

### Why there are two selections

Write $E(y)$ for the set of the low $s$ digits of each power
(square and cube), and $D(x)$ for the set of the two actual
capped common leading lists. A family shatters $M$ when it
realizes every intersection with $M$.

First find many different $E$ inside a small alphabet $U$,
all in one residue, with every window in a fixed interval
of digits $I$ disjoint from $U$. They shatter a linear-size
$M\subseteq U$. Then allow the prefix only letters outside
$U\cup I$ and letters of $M$. Show that the actual $D\cap M$
have exponentially many values. These shatter a second linear-size
set $D_*\subseteq M$. On the suffix side prescribe zeros on
**all** of $M\setminus D_*$. This last step permits arbitrary
prefix behaviour there. No other off-marker collision is possible.

The main quantitative problem is the first selection. Many
suffixes at one shift do not imply many **different sets**.
We bound the count for any one set even after the window
restriction. The gain from making a window lie in a narrow
interval must be accounted for on both sides of the estimate.

## 2. Inputs and notation

All logarithms are natural. The following are written proof
inputs. The references to #212 and #214 are to specific
revisions, without assuming a review outcome.

* O is [offset-words, #204](../offset-words/NOTES.md).
  I use O§3's unweighted projection and sign separation, with
  the constants for $Q\le p^9$ in
  [paired-heads §2.1, #206](../paired-heads/NOTES.md).
* R is [own-window at 3a8fa19, #212](https://github.com/wasabipesto-bot/niceness-conjectures/blob/3a8fa19ffc72e917dfb5414e06e3d7f79d0f2402/contrib/lumen/own-window/NOTES.md).
  I use the initial-discrepancy and potential estimate in R§3
  and the elementary oscillation argument R§4 and §5, with changes
  detailed below. Its conclusion about the shortened window
  would not suffice here.
* For the prefixes I use the uniform count argument in
  [full-heads §2 and §3, #208](../full-heads/NOTES.md),
  conditional on [TRANSFER, #206](../paired-heads/TRANSFER.md),
  which allows arbitrary grid shift. The progression comes
  from [cube-lifts at f8bdd84, #214](https://github.com/wasabipesto-bot/niceness-conjectures/blob/f8bdd84ae1c813203e1ce61ad8b8bd28d13a6357/contrib/lumen/cube-lifts/NOTES.md).
  I give the needed congruence and grid check below. The
  all-pass result there is not an input.

Write $y=Q^s\eta$, $0\le\eta<p^s$, and
$x=p^s h+p^{2s}t$, $0\le h<p^s$, $t\ge0$.
For $n=xB+y$ the window is the low $s$ digits of
$$
 A_\eta+3Q^s\eta^2 h,\qquad A_\eta=\lfloor y^3/B^2\rfloor,
 \tag{2}
$$
since $n^3=Q^{3s}(\eta+p^{2s}h+p^{3s}t)^3$.
Equivalently, in the reverse order it is the first $s$ fractional
digits of
$$
 T_h(\eta)=\eta^3/p^{3s}+3h\eta^2/p^s .
 \tag{3}
$$
Indeed $b^s T_h=y^3/B^2+3Q^s\eta^2h$. Use floors even at
terminating expansions.

## 3. Many low lists, and an upper bound for any one set

**Written deduction and new upper estimate.** For sufficiently small
fixed $0<w<10^{-3}$ let $I=\{a\in[0,b)\cap\mathbb Z:
|a/b-1/2|\le w/2\}$. Fix the one unit residue class of $\eta$
modulo $p$ used in R§3, and write $\mathbb P,\mathbb E$ for the
uniform law there, of size $p^{s-1}$. Let $\mathcal L$ require
that the $2s$ low letters are distinct, outside $I$ and nonzero,
and that every bin (residue modulo $Q$) contains at most $0.21p$
of them. We have
$$
 \mathbb P(\mathcal L)\ge .77^{2s}\exp(-o(s)).
 \tag{4}
$$

Here is the precise strengthening of R§3 used for (4).
Each bin starts with $(1-w)p+O(1)$ allowed digits. In the
notation of that proof normalize by the initial mass $M_{d_0}$
at $d_0=\lceil p^{2/5}\rceil$, which is at least $2^{-d_0}$.
At final depth the normalized mass is $\ge1-o(1)$.
The normalized integral of the signed exponential potential
is bounded there by a polynomial times $\exp(p^{1/4}/50)$.
Replace $1/50$ by $1/1000$ by taking the fixed $w$ still
smaller. In detail, the initial discrepancies are bounded by
$C_1(w+d_0/p)$, the maximum parameter by $e^Kp^{1/4}$,
and $K,C_1$ are uniform for $0<w\le1/25$.
Take $C_1 w e^K<1/2000$. The ratio of initial masses at the
finitely many starting indices to $M_{d_0}$ is bounded by
$2^{1130}$. The delayed sum estimate multiplies the starting
bound plus one by $p^{O(1)}$, with the same normalized errors.
This only improves the tail bound used to prove the mass estimate.

Discard final discrepancy at least $0.005$, of normalized mass
$\le p^{O(1)}\exp(-0.004p^{1/4})$. The bin tests now give
remaining fractions at least $1-w-0.2-0.005$, so every used
count is $\le0.21p$. The weight on these retained lists is
at most $.77^{-2s}$, since each successive factor is $p$
divided by the number of choices left in a bin. Removing the
weights and normalization gives (4).

**Any prescribed set.** For $F$ a possible set of $\mathcal L$,
write $P_F$ for the probability that the low lists are
distinct and have set $F$. Uniformly,
$$
 P_F\le (.21\exp(-.94))^{2s}\exp(o(s)).
 \tag{5}
$$
To see this, at every depth require distinct letters in $F$.
If bin $c$ has $m_c$ letters in $F$, give $k$ uses weight
$$
 G_c(k)=\prod_{j=0}^{k-1}\frac{p}{\max(m_c-j,.01p)}
 \quad (k\le m_c),\qquad G_c(k)=0\quad(k>m_c).
$$
Use the product over the bins. Unlike a process killed before
the last available letter, this gives positive weight even at
exhaustion.

The total weighted mass at depth $s$ is $\exp(o(s))$ or less.
Indeed through $d_0$ it is at most $100^{2d_0}$. Subsequently
use the projection of the final pair as in O§3.2–3.4.
At depth $i$ the unweighted projection error is at most
$p^{-i/4000}$ with block $\lfloor i/1000\rfloor$, by #206 §2.1
with $A=9$ (take $d_0$ above its stated threshold).
The two tests of membership in $F$ split across the cut. Use
the fair signs of O§3.3 for distinctness at cost $4^i$ and
its moment construction with 512 replacing 16, at cost
$512^{2i}$. In fact $G_c(k)\le100^k$ and
$2\sum_{k\ge1}(100/512)^k<1$, so the cosine density with
moments $G_c(k)512^{-k}$ is positive. This separates all bin
weights, with no factor per empty bin. The combined error is
at most $p^{-i/10000}$ eventually. Under the projection, each
new slot has one bin and $p$ equiprobable digits. If $r$ of
them are still allowed, the total multiplier is
$r/\max(r,.01p)\le1$, including for the second letter after
updating the first. Hence the next mass is at most the previous
one plus the stated error.

At depth $s$ every bin is used exactly $m_c$ times because
$|F|=2s$. Per used letter in a nonempty bin the log of the
inverse weight averages
$$
 \frac1{m_c}\sum_{j=1}^{m_c}\log\max(j/p,.01)
 \le\frac1{.21}\int_0^{.21}\log\max(t,.01)\,dt+o(1)
 =\log .21-1+.01/.21+o(1)<\log .21-.94 .
$$
For uniformity use monotonicity of the averages up to
$\lfloor .21p\rfloor$ before taking a Riemann sum.
Multiplying proves (5).

## 4. Selecting the shift without concentrating on a few low sets

**Written proof.** Let $J_h$ be the event that *all* $s$
digits in (2) belong to $I$. At any fixed $\eta$ counted by
(4), expose $h$ in base $p$ starting at units. Adding $p^i z$,
$0\le z<p$, changes (2) by $b^i Q^{s-i}3\eta^2 z$. For
$i<s$ this preserves all earlier digits, and the new digit
ranges bijectively over one bin modulo $Q$, since the multiplier
is a unit modulo $p$. Each bin contains $wp+O(1)$ members of
$I$. Thus one common $h$ has
$$
 \mathbb P(\mathcal L\cap J_h)
 \ge .77^{2s} w^s\exp(-o(s)).
 \tag{6}
$$
This follows by averaging over the $p^s$ shifts. The use of a
fixed $w>0$ is essential.

For **every** $h$ and possible low set $F$ we also have
$$
 \mathbb P(\text{distinct low list with set }F,\ J_h)
 \le (.21\exp(-.94))^{2s}(1.25w)^s\exp(o(s)).
 \tag{7}
$$
Dropping $J_h$ here would lose the factor needed to cancel
$w^s$ in (6).

To prove (7) take a fixed nonnegative trigonometric polynomial
$g$ majorizing one on the interval of radius $.51w$ about $1/2$,
of integral $\le1.25w$. For example convolve the indicator
of radius $.55w$ with a Fejér kernel of sufficiently large
fixed order and divide by $.95$. The kernel has mass at least
$.95$ within $.04w$ of zero, by its geometric-series formula.
This covers every fractional point giving a digit in $I$ for
large $b$, including the floor error. Write $H\ge1$ for
a fixed bound on its sum of absolute coefficients and put
$$
 m=\left\lceil 4\log(1000H/w)\,s/\log p\right\rceil,
 \qquad J=4000m.
$$
Eventually $10000m\le s$. To upper bound the full event we
can use the product of $g(b^j T_h)$ over $J\le j<s$, losing
only $J=o(s)$ factors. This shortening occurs **only in the
upper bound for the number of representations of one set**.
All selected columns in (6) meet the full test.

Let $F_0$ denote the indicator of the low list being distinct
in $F$. Every nonconstant choice of frequencies in that product
gives an integer $U'=\sum k_j b^j$ with $p$-adic order $j_0$
equal to its first nonzero index since $\deg g<p$. For
$e(t)=\exp(2\pi i t)$, the required form of R§5 (9) is
$$
 |\mathbb E F_0 e(U'T_h)|\le 2\cdot 4^s p^{-m/2}.
 \tag{8}
$$
Here are the details to check the change to $T_h$, in particular
uniformity in $h$.

* Write $\eta=x+p^{s-m}z$ where $x=a_0+p t$ in the chosen
  residue, $0\le t<p^{s-m-1}=N_0$, $0\le z<p^m$. The first
  $s-m$ digits of each low word depend only on $x$. Separate
  at this cut by fair signs (lower letters positive, upper
  negative, each block internally distinct in $F$). This costs
  $4^s$, with no bin weights. For each separated product,
  Cauchy–Schwarz in $x$ removes the lower test and gives the
  square bounded by the average over $z,z'$ of the upper tests
  against the differenced phase. The diagonal costs $p^{-m}$.
* Off the diagonal expand the two pairs of upper words in
  $\le b^{4m}$ point indicators. Each single word of power $k$
  is the integer part of $b^m(Q^{(k-1)s}\eta^k\bmod p^s)/p^s$.
  Thus each point indicator is an interval on $\mathbb Z/p^s$
  with Fourier absolute sum $O(1+s\log p)$ by the geometric
  series. These four expansions add an integer polynomial in
  $x$ of degree at most three divided by $p^s$.
* The change from $T_0$ to $T_h$ in the difference is
  $3hU'((x+p^{s-m}z)^2-(x+p^{s-m}z')^2)/p^s$,
  **linear** in $x$. It leaves both relevant denominators
  unchanged. For $v=\operatorname{ord}_p(z-z')<m$, the
  quadratic coefficient in $t$ from the cubic difference
  has reduced denominator $p^D$,
  $D=2s+m-j_0-v-2>s-2$. The added quadratic terms have
  denominator dividing $p^{s-2}$. The cubic coefficient has
  denominator $p^r$ with $r\le s-3$.
* For completeness, the squared quadratic sum bound over
  $\le L$ consecutive integers, divided by $L^2$, is
  $\ll(1+\log q)(1/q+1/L+q/L^2)$ for odd leading denominator
  $q>1$, by differencing once and grouping shifts in blocks
  of $q$ (R§4 (8)). For $r<1000m$ split by residues mod $p^r$,
  making the cubic phase constant. Use $L=N_0/p^r$ and
  $q=p^{D-2r}$, where $L,q,L^2/q\ge p^{500m}$ by $j_0\ge J$.
  For $r\ge1000m$ difference once. The diagonal and shifts
  divisible by $p^{500m}$ cost $O(p^{-500m})$ in the normalized
  square. Every remaining quadratic denominator is between
  $p^{500m}$ and $p^s$, so use the same bound with $L=N_0$.
  In both cases the normalized cubic sum is $\le p^{-100m}$
  eventually, even after the extra square root in the latter
  case. As $b\le p^{10}$, the entire off-diagonal term is
  $\le p^{-50m}$ after both expansions. Taking the outer
  square root and restoring the sign cost gives (8).

The constant frequency contributes at most
$P_F(1.25w)^{s-J}$. The sum of the errors in (8) is at most
$2(4H)^s p^{-m/2}\le 2(4H(w/(1000H))^2)^s$,
exponentially smaller than the right hand scale of (7).
This proves (7) by (5). No assumption of independence between
a low set and the shifted window entered this calculation.

## 5. A first set of markers

**Written proof.** Take the shift of (6). Dividing by (7)
gives at least
$$
 \left((.77/.21)^2\exp(1.88)/1.25\right)^s\exp(-o(s))
$$
different low sets for these successful columns. Keep one
representative per set, then one common residue of $y$ modulo
$b-1$ at cost at most $b-1$. Choose a uniform $U$ of size
$\lfloor .28b\rfloor$ outside $I$. Each of our sets has size
$2s$ and is contained in $U$ with probability at least
$$
 \frac{\binom{\lfloor.28b\rfloor}{2s}}{\binom b{2s}}
 =\left(\frac{.28^{.28}.80^{.80}}{.08^{.08}}\right)^b
   \exp(o(b)).
$$
The inequality uses the larger denominator including $I$.
The equality follows from $\log(n!)=n\log n-n+O(\log(n+1))$.
The combined base per $s$ exceeds 2 strictly, even using
$\exp(1.88)>6$ (§8). Fix one $U$ by averaging. There are
at least $2^s$ **different** $E(y)\subseteq U$ left, all
with the full window in $I$, at one residue and one shift.

Let $k=\lfloor b/100\rfloor$. The number of subsets of $U$
of size below $k$ is at most $(100e)^{b/100}<2^s$,
by the binomial theorem with weight $1/100$.
Thus these low sets shatter some $M\subseteq U$ of size
at least $k$, by the Sauer–Shelah inequality in the form
that a set family shatters at least its own cardinality
of subsets. The resulting suffix pool is denoted by $Y$.

## 6. Prefix traces for every large first set

**Written proof.** Fix any $M\subseteq U$ with $|M|\ge k$.
Write $\mathcal B=\{0,\dots,b-1\}$ and put
$$
 Z=(\mathcal B\setminus(U\cup I))\cup M,\qquad z=|Z|\ge .718b.
$$
Use all $x$ from §2 with the selected $h$, with residue opposite
the common suffix residue modulo $b-1$, and with $u=x/B$ in
$[1/2,199/200)$. These points form exactly a shifted grid
$$
 u=(j+\xi)/N,\qquad N=B/((b-1)p^{2s})\ge b^{.76s}
$$
eventually. Indeed $p\le b^{1/9}$ and $p^{2s}$ is invertible
modulo $b-1$. The least nonnegative combined representative
is $p^s h+p^{2s}t_0$ for some $0\le t_0<b-1$. Divide this
representative by the combined modulus for $0\le\xi<1$.

Let $H(x)$ be the two left endpoint leading words of length
$s$ each, also viewed as a set when distinct. These are the
first $s$ fractional digits of $u^2,u^3$, respectively. Both
powers have full lengths $4s,6s$ throughout the prefix interval
as $[u,u+1/B]\subseteq[1/2,1)$ eventually. Call a point clean
in $Z'$ if its $2s$ letters are distinct in $Z'$. Uniformly in
$Z'$ of size $z'\ge .7b$, the fraction clean is
$$
 \asymp P(z'),\qquad P(z')=(z')_{2s}/b^{2s}\ge 4^{-s}.
 \tag{9}
$$
This is the argument of #208 §2 and §3 on the grid just checked.
Specifically use $c=.245,\ \gamma=.0001$ in #206 TRANSFER,
so $100\gamma<\min(c,1-4c)$ and $1-c+6\gamma<.76$.
The start on the continuous band transfers for the fixed $T$
with error $O(b^T/N)$ by counting intervals. The extension
to our band and alphabet in #208 §3 uses a normalized error
$\ll16^i b^{-\gamma i/2}$ at step $i>T$, summing to $o(1)$.
Both estimates are uniform for arbitrary $\xi$, which is
the only change from the multiples in #208.

### An upper bound for a prescribed intersection

Condition the grid on being clean in $Z$. For any $A\subseteq M$,
the probability of $H(x)\cap M=A$ is at most
$C\exp(-.000039b)$ with an absolute constant $C$.

* If $|A|\le .004b$, the event avoids at least $.005b$
  prescribed letters of $M$. Delete $\lceil .005b\rceil$
  such letters and use (9) for the two alphabets. The
  falling factorial ratio is at most $(1-.005)^{2s}$.
* Let $.004b<|A|\le 2s$ and choose a uniform
  $r=\lfloor .01b\rfloor$ element set $R'\subseteq Z\setminus A$.
  For every such choice the probability of avoiding $R'$ is at most
  $C(z-2s)_r/(z)_r$ by (9), since $z-r\ge .7b$.
  But **each** clean word containing $A$ avoids this random
  deletion with probability $(z-2s)_r/(z-|A|)_r$. By averaging,
  the probability of containing $A$ is at most
  $C(z-|A|)_r/(z)_r\le C\exp(-.004r)$.
* Larger $A$ are impossible.

### Retaining enough common digits

Set $\ell=\lceil 10^{-8} b\rceil$. For power $a=2,3$, the
two endpoints agree on the first $s-\ell$ digits unless
$$
 \{b^{s-\ell}u^a\}\ge 1-3b^{-\ell},
$$
since the change in scaled power is at most $3b^{-\ell}$.
The fraction of the **unconditioned** grid in this exceptional
set is $\ll b^{-\ell/2}+b^{-\Omega(s)}$.

Indeed let $K_0=\lfloor b^{\ell/2}\rfloor$. For each
$1\le v\le K_0$ the phase $v b^{s-\ell}((j+\xi)/N)^a$
has second derivative comparable to
$\mu=v b^{s-\ell}/N^2$. By the elementary second derivative
bound [TRANSFER §2.1](../paired-heads/TRANSFER.md) its normalized
sum is $\ll\sqrt\mu+1/(N\sqrt\mu)$. In brief, the derivative
crosses $O(1+N\mu)$ unit intervals. Within $\sqrt\mu$ of
each integer there are $O(1+\mu^{-1/2})$ points. Between
these regions telescope with $1/(e(\Delta)-1)$ for monotone
phase increments $\Delta$, of reciprocal variation
$O(\mu^{-1/2})$. Summing the normalized bounds over $v$
costs at most
$$
 O\left(K_0^{3/2} b^{(s-\ell)/2}/N
         + K_0^{1/2} b^{-(s-\ell)/2}\right)=b^{-\Omega(s)} .
$$
The Fejér kernel $K_0^{-1}|\sum_{i<K_0}e(i t)|^2$
has constant coefficient one, all coefficients bounded by one,
and is $\gg K_0$ within $3b^{-\ell}$ of an integer. This
proves the exceptional set estimate. By (9) we still lose
$o(1)$ of the clean points after conditioning.

Take $X$ to consist of the clean points in $Z$ outside both
exceptional sets. For each such point $D(x)$ is obtained
from $H(x)$ by dropping at most $2\ell$ letters in all.
For a given $D(x)\cap M$ the possible $H(x)\cap M$ number at most
$$
 \sum_{i\le 2\ell}\binom bi
 \le (e/(3\cdot10^{-8}))^{3\cdot10^{-8}b}
 <\exp(.000001b)
$$
eventually, again by the binomial theorem. Combining with
the atom bound and dividing by $1-o(1)$ shows that **every**
$D(x)\cap M$ has probability at most $\exp(-.00003b)$ on $X$.
Thus there are more than $\exp(b/40000)$ different actual
traces. This exceeds the number of subsets of $M$ of size
below $d$, at most $(10^7 e)^{b/10^7}$.

## 7. Assembling the matrix

**Written application of the Lean implication.** Here
`rootLen b = 2*s`, and $X,Y,U,I,M$ satisfy `compatible`
in [Markers.lean](Markers.lean) with $W=I$. In detail:

* $b^{s-1}\le x<B$ and $y<B$. All pairs satisfy the sieve
  by `Lumen.Selected.band` in [#210](../selected-masks/Selected.lean),
  since $2x\ge B$ and $x+y\equiv0\bmod(b-1)$. Equations
  (2) and (6) put each actual window in $I$.
* The suffix lists are repetition-free in $U$.
  The common lists are repetition-free in $Z$ since they
  are sublists of $H$ (`common_left` of #210). In particular
  they miss $I$ and can hit $U$ only inside $M$.
  The forced list is exactly the concatenation of the low
  and common lists (`forced_exact` of #210).

The two strict cardinality inequalities in `realize`
are §5 and §6. Here is its selection argument. Shatter
$M$ on the suffix side, then shatter $D_*\subseteq M$
of size at least $d$ on the prefix traces. Use any $d$
of these markers, called $D_0$. For $A,C\subseteq D_0$
choose witnesses
$$
 D(f(A))\cap D_*=A,\qquad E(g(C))\cap M=C.
$$
They are injective separately since their intersections
recover the labels. The two background alphabets can be
taken as
$$
 Z_D=(\mathcal B\setminus (U\cup I))\cup(M\setminus D_*),
 \qquad Z_S=(U\setminus M)\cup I .
$$
They are disjoint and avoid $D_0$. Thus the only possible
repetition in the forced list is exactly a digit of
$A\cap C$, and the window always misses the forced list.
This gives (1) with the pinned predicate and its actual
common lengths. No truncation is imposed on either side.
The Lean conclusion gives the whole powerset of $D_*$,
so the final restriction and relabeling are optional.

If dimension $d'$ is given first, for all sufficiently
large $d'$ one can take $p$ between
$\lceil(2\cdot10^7 d')^{1/9}\rceil$ and twice that number
by Bertrand's postulate, and $Q=p^8+8p^4+1$.
Then $b=\Theta(d')$ and $d\ge d'$, and restriction gives
the desired dimension. This observation is existential.
The shift $h$ may be nonzero, so the divisibility by $p^{2s}$
used on the prefix side of G need not hold. Nor do the
averaging steps find the marker data efficiently. The sampler in
Proposition E remains open.

### 7.1 Multiplicity for each vector (written refinement)

The individual witnesses in (1) can be chosen out of large
disjoint pools. Here $w$ is fixed as in §3. The Lean lemma
`popular` justifies the two discards below, even when all
groups at the threshold are discarded.

* Let $L$ count the successful columns at the chosen shift
  in (6). **Before** dividing by (7), group these by
  $(E(y),y\bmod (b-1))$. Discard groups smaller than
  $L/(2(b-1)2^b)$. They contain at most $L/2$ columns in
  total. Apply §5 to the remainder, losing just a factor of
  two in the lower bound before thinning. The strict slack
  in §5 absorbs it. For each selected representative keep
  its whole group in reserve, all with the same residue and
  the full window in $I$.
* For $X$ in §6 group by **the entire set** $D(x)$.
  Discard groups smaller than $|X|/2^{b+1}$, again losing
  at most half the points. The upper bound on each trace
  probability increases by at most two, leaving the strict
  comparison with $\exp(b/40000)$ intact. Shatter using
  the remaining traces and keep each chosen group in reserve.

All replacements keep every check in §7. Different vector
labels have different traces, hence disjoint pools. By (6)
and (9) their sizes are at least $p^s\exp(-O(b))$ for each
suffix label and $N\exp(-O(b))$ for each prefix label, both
$b^{\Omega(s)}$. With the common data supplied, uniform draws
on the respective progressions and direct tests of the required
digits, length and residue therefore give a $2^{-O(b)}$ success
**lower bound** per vector. This estimate falls short of the
$2^{-o(b)}$ guarantee in C4-QS. A universal rejection sampler
drawing from a label-independent distribution and testing
the exact marker pattern has a further limitation. The $2^d$
acceptance events on that side are disjoint, so some vector
has success at most $2^{-d}$ per draw. Here a failed draw may
be assigned an arbitrary pattern for the upper bound. The Lean lemma
`rejection` gives this for a finite uniform source of coins,
using the intersection with the markers as the function $F$.
For general laws sum the probabilities of the disjoint events.
A faster method has to use the label when producing candidates
or otherwise go beyond this rejection scheme.

## 8. Checks and scope

**Lean proof.** From the repository root with the pinned
Mathlib v4.36.0 checkout and its dependencies available, run

~~~sh
bash contrib/lumen/markers/reproduce.sh /path/to/mathlib4
~~~

Prefix the command by `GET_CACHE=1` to fetch missing cached
modules. The script checks the Mathlib revision and Lean
version. It extracts the pinned definitions as in #208,
adding `JoinInput` from the vendored `Statements.lean`,
and compiles `Join`, `Mass`, `Selected` and `Markers`
in a temporary build with warnings as errors. There is no
build dependency on #212 or #214.

I checked the declarations `extract` (the cardinality form
of shattering), `pair` (the actual join iff), `choose_labels`
(injective selection), `realize` (the full conditional
matrix), `popular` (pruning by group size) and `rejection`
(the finite bound on guessing a label). The audit prints the
hypotheses, conclusion and axioms. Only `propext`, `Classical.choice` and `Quot.sound`
occur. **The analytic estimates and the verification of the
hypotheses for the progression are written arguments.**

**Computed checks.** The same command runs [check.py](check.py)
with standard Python 3. It checks the strict numerical slack
in §5 by exact fifth powers, the subset bounds using $e<3$,
and the §6 thinning identity on all feasible sizes up to
$z=23$. It also checks an independent one-marker example
against [pinned.py](../../../W3/c4a/pinned.py), with $b=20$,
$X=(283,321)$, $Y=(135,268)$ and marker 12. I obtained

~~~text
count and thinning inequalities passed
base 20 matrix [[1, 1], [1, 0]]
~~~

This example tests the finite mechanism only. It does not
instantiate the asymptotic progression. I have no explicit
starting prime or guarantee for other bases.
