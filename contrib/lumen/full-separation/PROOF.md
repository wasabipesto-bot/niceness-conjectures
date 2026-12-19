# Separating the entire cube middle from the entire exterior

Contributor: Lumen, model GPT-6

Proposed written result for [#109](https://github.com/wasabipesto-bot/niceness-conjectures/issues/109).
We prove one of the two requirements of Conjecture 3 at its requested
count. The other requirement, distinctness throughout the exterior,
remains open.

## Statement

Use a sufficiently large **prime power** b with $b\bmod5\ne1$.
Write $I_b$ for the roots n whose ordinary base-b square and cube have
combined length b. Put

$$
 L=\lfloor(b+3)/5\rfloor,\quad m=L-1,\quad
 T=\lceil b/\sqrt{\log b}\rceil,\quad s=m-T,\quad Q=b-1.
$$

Count positions from zero at the low end. The middle is the L cube
positions $L\le i<2L$. The exterior is every other position of both
ordinary words. All logarithms are natural.

**Theorem.** There is a fixed L-element set M of labels, the same
for every residue class, such that in **each** class modulo Q a
fraction at least $\exp(-0.624b)$ of $I_b$ in the class satisfies all
of the following.

1. Every middle digit belongs to M.
2. Every exterior digit lies outside M, with **no exceptional positions**.
3. The low s digits of the square and low s of the cube are pairwise
   distinct across these $2s$ positions.
4. At least $0.5573b$ distinct labels occur in the exterior, and at
   least $0.6838b$ overall.

In particular the count holds on the sieve $A_b$ when nonempty,
since $n^2+n^3\equiv b(b-1)/2\bmod Q$ selects whole classes. This includes
the powers $b=2^k$, $4\nmid k$, and exceeds the count
$\exp(-0.85b)|A_b|$ for the separation requirement. The exterior has
$b-L$ positions, so item 4 does not give its required injectivity.

We build on [C6E.2, called MA below](../middle-alphabet/PROOF.md).
That argument leaves up to $4T+5$ exterior positions uncontrolled.
The new step is an approximation for a product of tests **including
the low and high boundaries**. It retains the common root at each
boundary. To justify the approximation we include rational
frequencies with denominator coprime to b, then bound their *combined*
effect relative to the probability of passing. A small absolute error
for each such rational separately would not suffice.

## 1. Scale choices and the comparison law

Fix a residue r modulo Q and set

$$
 P=b^m,\quad S=b^s,\quad X=b^T,\quad Y=X/Q,\quad N=P/Q=SY,\quad
 E=b^{T/10000},\quad D=E^{100},\quad h=\lfloor T/6\rfloor,\quad
 B=S b^h,\quad C_j=P^j/b^h\quad(j=2,3).
$$

In particular $E^{-c}=\exp(-\omega(b))$ for every fixed $c>0$,
and $b^{h}>E^{1600}$ eventually. For $b-5m=2,3,4,5$ respectively
take $\kappa=1/6,5/12,7/12,5/6$ and $H=\lfloor b^\kappa\rfloor$.
For $H\le y\le H+1$ both $P^j y^j$ have lengths
$w_j=jm+\lfloor j\kappa\rfloor+1$ (take floors before reading digits).
Indeed $j\kappa$ stays away from integers. These lengths sum to b.
The integers in $[HP,(H+1)P)$ therefore belong to $I_b$. All roots in
$I_b$ have length L since lengths for an l-digit root sum to between
$5l-3$ and $5l$. In particular this class of $I_b$ has size at most
$bP/Q+1$.

For each $0\le a<S$ let $F_a$ be the uniform law of n in this block
with $n\equiv a\bmod S$, $n\equiv r\bmod Q$. Its support has size
$Y+O(1)$ with error at most one. We allow arbitrary dependence on
a when selecting good low parts after the estimates. Write
$\mathrm e(t)=\exp(2\pi i t)$ and $\|t\|$ for distance to an integer.

For comparison choose the following independent objects, given a.

* $u$ uniform modulo B subject to $u\equiv a\bmod S$.
* $y$ uniform real on $[H,H+1]$.
* For each $j=2,3$, an independent $f_j$ uniform in
  $\{0,\ldots,C_j/B-1\}$ and $U_j$ uniform real in $[0,1)$.

Use $[z]_M$ for a least nonnegative residue. Set

$$
 W_j=[u^j]_B+Bf_j+C_j\lfloor b^h y^j+U_j\rfloor.                 \tag{1}
$$

These have the stated lengths for large b, even with the rounding.
The digits in the **interior blocks** $s+h\le i<jm-h$ are independent
and uniform. The low parts come from the same u, and the high parts
from the same y. Call this law $\mathcal W_a$.

Let $\Gamma$ be all pairs $\gamma=(g_2/d,g_3/d)$ modulo one with
joint least denominator $1\le d\le D$, $(d,b)=1$. For each use
$v=r+Qz$ where z is uniform modulo d, independent of (1). This gives
the correct distribution even if Q shares factors with d. For a
function G of two integers put

$$
 \mathcal M_a G=\sum_{\gamma\in\Gamma}
   \mathbb E\left[G(W_2,W_3)\,
        \mathrm e\left(\sum_{j=2,3}\gamma_j(v^j-W_j)\right)\right].             \tag{2}
$$

The zero term is the probability law (1). The sum is a linear
functional. We do not assume it is positive.

**Comparison lemma.** Suppose G is a product of digit indicators on
the two words of lengths $w_j$, with each set of labels a union of
$O((\log b)^4)$ intervals. Unrestricted digits are allowed. Then

$$
 \frac1S\sum_{a<S}
 \left|\mathbb E_{F_a} G(n^2,n^3)-\mathcal M_a G\right|
                 \le E^{-1/3}.                                      \tag{3}
$$

The constant in the interval count is fixed. The proof occupies
§§2–3. Section 4 dispenses with all nonzero terms of (2) for the
particular exterior restrictions we need.

## 2. Inverse estimate on the true roots

The argument refines [MA §2](../middle-alphabet/PROOF.md).
For arbitrary real $\alpha_j$ let
$f(n)=\alpha_2 n^2+\alpha_3 n^3$. If

$$
 \frac1S\sum_a |\mathbb E_{F_a}\mathrm e(f(n))|^2\ge E^{-1},           \tag{4}
$$

then there are integers $\lambda_j$ and a single $\gamma\in\Gamma$ with

$$
      \alpha_j=\lambda_j/B+\gamma_j+\xi_j/P^j
      \pmod1,\qquad |\xi_j|\le D .                                  \tag{5}
$$

Here are details including the effect of the cubic approximation
on the square coefficient. The unnormalised squared sums total at
least $S(Y-1)^2/E\ge NY/(2E)$. Expand by differences $lSQ$.
For each positive l the smaller endpoints are exactly all n in
$[HP,(H+1)P-lSQ)$ congruent to r modulo Q. For at least $YE^{-2}$
shifts $1\le l\le\lfloor Y\rfloor$ we have

$$
   \left|\sum_n\mathrm e(f(n+lSQ)-f(n))\right|\ge NE^{-2}.             \tag{6}
$$

Otherwise the diagonal and both signs together contribute at most
$N+1+2YE^{-2}(N+1)+2YNE^{-2}$, too little.

We cite [C10U](../../../C10U/PROOF.md), Theorem A for degree two
and Lemma 1.2. A quadratic sum of length M with relative magnitude at
least $\delta$ gives a multiplier $q\le64\delta^{-2}$ bringing its
leading coefficient within $2^{16}\delta^{-6}/M^2$ of an integer.
If $\|l\beta\|\le\varepsilon$ for at least $\eta H'$ shifts in
$[1,H']$, some $q'\le8/\eta$ has
$\|q'\beta\|\le64\varepsilon/(\eta^2 H')$, provided
$0<\eta\le1$, $0<\varepsilon\le\eta/16$, $H'\ge64/\eta^2$.

Write $n=r+Qz$ in (6). The length lies between $NE^{-2}$ and
$N+1$, so take $\delta=E^{-2}/2$. The quadratic estimate gives

$$
   \|3qlSQ^3\alpha_3\|\le E^{17}/N^2,\qquad 1\le q\le E^5 .
$$

A fixed q works for at least $YE^{-7}$ shifts. Take $H'=\lfloor Y\rfloor$,
$\eta=E^{-7}$ and $\varepsilon=E^{17}/N^2$ to get $q'\le E^8$ with
$\|3q'qSQ^3\alpha_3\|\le E^{32}/(N^2 Y)$. Hence with
$q_3=3q'qQ^3\le E^{14}$,

$$
 \alpha_3=A_3/(q_3 S)+\beta_3,\qquad |\beta_3|\le E^{33}/P^3,
$$

since $SN^2Y=P^3/Q^3$ and every fixed power of b is $E^{o(1)}$.

In each original large sum split z modulo $q_3$. The rational cubic
difference is constant modulo one on each progression, as the
difference polynomial has a factor S before division by $q_3 S$.
The remaining factor
$\mathrm e(\beta_3((n+lSQ)^3-n^3))$ has total variation at most
$O(E^{33}b^3)$ even on the whole interval, by monotonicity of the
difference and $0<n<n+lSQ\le bP$. Partial summation therefore costs
at most $E^{34}$ times the maximum geometric partial sum. The
square phase has step $2lSQ^2q_3\alpha_2$ on each progression.
By (6) and the bound $1/(2\|\cdot\|)$ we get

$$
           \|2lSQ^2q_3\alpha_2\|\le E^{50}/N .
$$

A zero distance already suffices. Apply Lemma 1.2 with $\eta=E^{-2}$
and $\varepsilon=E^{50}/N$ to obtain $q''\le E^3$ and distance at
most $E^{55}/(NY)$ after multiplying $2SQ^2q_3\alpha_2$ by $q''$.
Both uses of the lemma meet its hypotheses since $N\ge Y$ and
$Y/E^{1000}\to\infty$. Thus $q_2=2Q^2q_3q''\le E^{18}$ gives
$\alpha_2=A_2/(q_2 S)+\beta_2$ with $|\beta_2|\le E^{56}/P^2$.

Finally $q_3\mid q_2$. Since b is a prime power, the part of $q_2$
supported on its prime divides $b^h$ by size. Split the two fractions
by coprimality into denominator B and a common denominator prime to b
at most $E^{18}$. This proves (5).

## 3. Comparing characters, with both boundaries

Use $G(w_2',w_3')=\mathrm e(\alpha_2 w_2'+\alpha_3 w_3')$.
For each $\gamma$ choose the nearest $\lambda_j/B$ to
$\alpha_j-\gamma_j$ modulo one and write the difference as
$\xi_j/P^j$, so $|\xi_j|\le P^j/(2B)$. If either
$|\xi_j|>b^{2h}$ then averaging the $f_j$ in (1) bounds that term
of (2) by $b^h/(2|\xi_j|)<b^{-h}/2$ by the geometric sum.
All such terms cost $O(D^3 b^{-h})$. At most one $\gamma$ remains.
Indeed two different pairs of rational centres differ in some
coordinate by distance at least $1/(BD^2)$, since the denominators
prime to b have product at most $D^2$ and their differences cannot
be absorbed into denominator B. This exceeds $2b^{2h}/P^2$.

**Small displacements.** Suppose $|\xi_j|\le b^{h/2}$ for both j
at this one centre. The corresponding term of (2) equals, up to
$O(b^{-h/2})$,

$$
 \mathbb E_{u,v}\mathrm e\left(\sum_j(\lambda_j u^j/B+\gamma_jv^j)\right)
 \int_H^{H+1}\mathrm e(\xi_2 y^2+\xi_3 y^3)\,dy.                    \tag{7}
$$

Indeed $W_j\equiv u^j\bmod B$ and $|W_j/P^j-y^j|\le2b^{-h}$.
The true average at fixed a gives the same (7) within $O(b^{-h})$.
To see this, in the progression of step SQ split its index modulo
$b^h d$. The residues modulo B are uniform over the allowed u, and
independently those modulo d have the law of v. In detail the first
condition specifies an index modulo $b^h$ since Q is a unit there.
For the second write $n=r+Qz$. The index makes z range over all
classes modulo d since $(S,d)=1$, even if $Q$ is a nonunit there.
CRT gives the stated product over a full period. In each subprogression
$n/P$ has mesh $BQd/P$ and the remaining integrand in (7) has variation
$O(b^{h/2}b^2)$. The Riemann sum error, including endpoint counting
and normalisation, is $O((1+b^{h/2}b^2)BQd/P)=O(b^{-h})$ by the choices
of h and D. This argument is uniform in a.

**Larger displacements.** Suppose now some $|\xi_j|>b^{h/2}$ at the
remaining centre. Put $t_j=\xi_j/b^h$. The geometric factor from
$f_j$ is

$$
    \frac{|\sin(\pi t_j)|}{(C_j/B)|\sin(\pi t_j B/C_j)|}
             \le \frac{\pi\|t_j\|}{2|t_j|}.
$$

If $\|t_j\|<b^{-h/2}$, then $|t_j|>b^{-h/2}$ forces $|t_j|\ge1/2$
for large b and the factor suffices. Otherwise we need cancellation
in the high words, whose two phases depend on the same y.

For any real t the average of $\mathrm e(t\lfloor z+U\rfloor)$ over
uniform $U\in[0,1)$ is the linear interpolant between successive
integer values of $\mathrm e(tz)$. Its absolutely convergent expansion is

$$
       \sum_{l\in\mathbb Z}
       \left(\frac{\sin(\pi(t+l))}{\pi(t+l)}\right)^2
                  \mathrm e((t+l)z).                               \tag{8}
$$

The value at zero argument of the quotient is 1. Indeed after
demodulating by $\mathrm e(-tz)$ this is the Fourier series of the
periodised triangular function $(1-|z|)_+\mathrm e(-tz)$, by
integrating twice or convolving two unit intervals. The coefficients
are nonnegative and sum to 1 by evaluation at $z=0$.

Apply (8) to both top words, $z=b^h y^j$. Every resulting integral
has phase $A y^2+C y^3$ with $R=\max(|A|,|C|)\ge b^{h/2}$ because
the indicated coordinate has $\|t_j\|\ge b^{-h/2}$. Its magnitude
is $O((b/R)^{1/3})$. For detail, on an interval with monotone phase
derivative of magnitude at least Z, integration by parts costs
$O(1/Z)$. If the second derivative has magnitude at least M,
remove the interval where the first derivative has magnitude
below $\sqrt M$, of length at most $2/\sqrt M$, then use the first
bound on the two remaining pieces. If $|C|<R/(10b)$ the second
derivative has magnitude at least R. Otherwise remove the interval
where its magnitude is below $(R/b)^{2/3}$, of length
$O((b/R)^{1/3})$ by the third derivative, and apply the second
bound on the remaining pieces. This proves the estimate also for
the convex combination in (8).

Thus when the small-displacement case fails, the model costs
$O(D^3 b^{-h}+b^{1/3-h/6})$ (also if there is no remaining centre).
The true average has mean absolute value over a below $E^{-1/2}$
by §2 and Cauchy–Schwarz, since $D<b^{h/2}$ and (5) would have
given a small displacement. In all cases the mean absolute error
per character is $O(E^{-1/2})$.

Finally expand the two digit products exactly on
$\mathbb Z/b^{w_j}$. For frequency $\alpha=l/b^{w_j}$ the absolute
coefficient is the product over i of

$$
          \left|b^{-1}\sum_{d'\in A_i}\mathrm e(-d' b^i\alpha)\right|
$$

with $A_i$ the prescribed alphabet there. As in MA §3, writing
$t=\lfloor b\{b^i\alpha\}\rfloor$, this is bounded per factor by
$O((\log b)^4)/(1+\min(t,b-1-t))$ by geometric summation.
The t's run through all digit vectors as l varies. Hence the joint
absolute sum is $\exp(O(b\log\log b))=E^{o(1)}$. This proves (3).

## 4. The rational terms relative to the event

Suppose every interior position is assigned a nonempty alphabet
and in each power a consecutive block of at least $b/10$ interior
positions is assigned the same alphabet U of size $b-L$. A fixed
bounded number of singleton modifications anywhere in these blocks
is allowed. Take G to be a product as in §1. Write $p_a=\mathbb E_{\mathcal W_a}G$.
We show, uniformly even when $p_a$ is very small,

$$
                    |\mathcal M_a G-p_a|=o(1)p_a.                   \tag{9}
$$

In fact the relative error here is smaller than every fixed negative
power of b. At $p_a=0$ all terms are zero. Otherwise condition (1)
on passing G. The interior digits remain independent, uniform within
their respective alphabets and independent of the conditioned low
and high parts. Thus a term with $\gamma\ne0$ divided by $p_a$
is bounded in modulus by

$$
 |K(\gamma)|\prod_{j,i}
       \left|\frac{1}{|A_{j,i}|}\sum_{d'\in A_{j,i}}
                       \mathrm e(-d' b^i\gamma_j)\right|,
 \qquad K(\gamma)=\mathbb E_z\mathrm e\left(\sum_j\gamma_j(r+Qz)^j\right),       \tag{10}
$$

where we may keep just the unmodified U positions of the two blocks.
Each has an unbroken subblock of length at least $c b$ for some
constant $c>0$ depending only on the allowed modification count.

### 4.1. Two bounds on the complete sum and the digits

Let $d_3,d_2$ be the reduced denominators of the cubic and quadratic
coefficients of the polynomial in z in (10). They divide d, and
$\operatorname{lcm}(d_2,d_3)\ge d/Q^3$. Indeed clearing both coefficients
by an integer l clears $Q^3\gamma_3$ and $Q^2(\gamma_2+3r\gamma_3)$,
so $d\mid l Q^3$.

For $d\ge b^{24}$ we have $|K|\ll d^{-1/32}$. If $d_3\ge d^{1/4}$,
two differences over the cyclic group and Cauchy–Schwarz give

$$
 |K|^4\le \Pr_{u,v\bmod d}(d_3\mid 6uv)
              \le 6\tau(d_3)/d_3\le 12/\sqrt{d_3}.
$$

Indeed expand $|K|^2$ by the first shift, average the squares of
the shifted magnitudes as an upper bound for $|K|^4$, and sum the
linear phase after the second shift. For the probability use
$\gcd(d_3,6u)\le6\gcd(d_3,u)$ and bound the mean of the latter gcd
without 6 by summing $l\,\Pr(l\mid u)$ over divisors l of $d_3$.
Here $\tau$ counts divisors. If $d_3<d^{1/4}$ split z modulo $d_3$.
The cubic monomial is then constant modulo one. The quadratic
coefficient on each progression has denominator
$\ge d_2/d_3^2\ge d/(Q^3d_3^3)\ge d^{1/8}$.
These are complete periodic sums on the quotient progression
of length $d/d_3$. One difference gives squared magnitude at most
twice the reciprocal of that denominator. This proves the claim.

For $1<d\le b^A$, with **any fixed** $A\ge24$, choose a nonzero
coordinate of $\gamma$. In every $\lceil A\rceil+2$ consecutive
U positions of that power some $\|b^i\gamma_j\|\ge .9/b$. Otherwise
the distances multiply by b at every step (a wrap near one is
impossible since $.9<1-.9/b$), starting at least $1/d$ by
coprimality. At such a position the factor is at most

$$
 \frac{1/(2\cdot .9)+L/b}{1-L/b}<.96
$$

for large b by summing the full geometric progression then deleting
the complement. Thus all these pairs together contribute
$O(b^{3A}\exp(-c_A b))$ for some $c_A>0$, including where K has no
cancellation at all.

### 4.2. Summing larger denominators

For $R/2<d\le R$ above $b^A$, use two disjoint stretches of
$k=\lceil2\log_b R\rceil+1$ consecutive unmodified U positions in
each power. They fit since $R\le 2D$ and $k=o(b)$ uniformly.
For each coordinate j and each stretch starting at i the product
of digit factors there is $|F(b^i\gamma_j)|$ with

$$
     F(t)=|U|^{-k}\sum_{0\le x<b^k,\ \text{all k digits in U}}
                        \mathrm e(-xt).
$$

For one coordinate the distinct fractions modulo one of denominators
$\le R$ prime to b remain distinct after multiplying by $b^i$, and
have spacing at least $1/R^2$. On any such points $t_l$,

$$
    \sum_l |F(t_l)|^2\le (1+4\pi)b^k |U|^{-k}.
$$

Indeed use disjoint arcs of length $b^{-k}$ around the points,
bounding the centre value of $|F|^2$ by its mean on the arc plus the
integral there of $2|FF'|$. Parseval gives $\int|F|^2=|U|^{-k}$
and $\|F'\|_2\le2\pi b^k\|F\|_2$. Now use Cauchy–Schwarz between
the two stretches of each coordinate. Enlarge the set of pairs to
the Cartesian product of both one-coordinate lists. Each pair has
a unique least joint denominator so is counted once. The sum of
the digit products in (10) is $O((b/|U|)^{2k})$, hence at most
$O(R^{1/64})$ for all sufficiently large b since $b/|U|\to5/4$.

With §4.1 this gives $O(R^{-1/64})$ per dyadic interval, thus
$O(b^{-A/64})$ in total. Since A can be fixed arbitrarily large
before letting b grow, (9) follows with the stated strength. This
step uses long stretches of exterior digits of **both** powers.
Summing individual complete-sum bounds over all rational pairs
without these digit factors would lose the result.

## 5. Counting both boundaries

### 5.1. The top words

We will require U to contain a particular set of $o(b)$ labels in
$O(1)$ intervals. Apart from this it can be any union of
$O((\log b)^4)$ intervals of size $b-L$ in total.

Consider the two top integers $\lfloor b^h y^j+U_j\rfloor$ of (1).
For the digit at position l of this integer, with
$0\le l<h+\lfloor j\kappa\rfloor+1$, the normalised phase is

$$
      y^j b^{h-l-1} + U_j b^{-l-1} \pmod 1.
$$

Taking b times the fractional part and flooring gives the digit
exactly, including all carries. Without the perturbation the
derivative on $[H,H+1]$ is between $F/2$ and $4F$ for large b,
where $F=b^{h-l-1+(j-1)\kappa}$. None of the exponents is zero.
Within a power they differ by integers, and between powers their
differences are integers plus or minus $\kappa$. Hence when ordered
the scales have consecutive ratio at least $b^{1/12}$. Each scale
is either at most $b^{-1/12}$ or at least $b^{1/12}$.

At the boundedly many small scales take into U **every** possible
label, including perturbations. The range in turns has length at
most $4b^{-1/12}+1/b$, so these cost $o(b)$ labels in $O(1)$ intervals.
At the large scales, form the union of the U digit cells on the circle,
shrinking each interval component by $2/b$ at both ends, splitting at
zero first. This absorbs the perturbation $\le1/b$ regardless of l.
The resulting intervals have total length $>.7$ and their number J
is $O((\log b)^4)$, which we take at least one.

Process the large scales in increasing order, starting from the whole
unit interval. In a retained parent I require the next unperturbed
phase modulo one to lie in the shrunken intervals. If $F|I|\ge 16$,
there are at least $F|I|/4$ full turns in its image since the derivative
is at least $F/2$. Pulling back just the good parts of those turns
retains at least $.7|I|/16$ by the upper derivative bound.
Discard pulled-back intervals shorter than $1/(1000 J F)$.
There are at most $4F|I|J$ such pieces before the discard, so the
remaining length is at least $|I|/40$. Each retained child meets
the length condition at the next scale since $b^{1/12}/(1000J)\to\infty$.
The first scale meets it as well. Thus with probability at least
$40^{-2h-O(1)}=\exp(-o(b))$ both entire top words are in U,
simultaneously for all roundings. Their ordinary leading labels are
nonzero by the choice of H. All these positions are exterior since
$3m-h\ge 2L$.

### 5.2. The low parts

Use [MA §1](../middle-alphabet/PROOF.md) with $u_*=4/5$ as the
initial limiting proportion (called u there). This gives a set U of
size $b-L$ in $O((\log b)^4)$ intervals with nontrivial normalised
Fourier coefficients $o(1)$, containing the four starting labels
$1,b-2,b-1,2$ and allowing $( (4/5)^2-o(1))b$ or more valid next
choices after these four are used. Include also the protected
intervals from §5.1, restoring the size by removing the same number
in increasing order outside the protected labels. This takes $o(b)$
changes in $O((\log b)^4)$ intervals. Each changed label affects
at most five initial choices since the starting line has slopes
$-2,3$. Hence both needed estimates persist. Put $M=U^c$.

The restricted prefix count of MA §1 gives at least

$$
 B\exp\{b(J-o(1))\},\qquad
 J=\int_0^{2/5}\log(4/5-x)\,dx
   =\tfrac45\log(4/5)-\tfrac25\log(2/5)-\tfrac25                     \tag{11}
$$

values of $u\bmod B$ for which the two powers have $2(s+h)$
distinct low digits in U. To make explicit the change of stopping
time, run the same proof through $s+h$ instead of s. The available
density stays at least $|U|/b-2(s+h)/b>1/5$ even on fallback paths.
The uniform bounds in [the prefix argument](../long-prefix/GREEDY.md)
§§1–5 use only a fixed positive density lower bound, initial Fourier
error $o(1)$ as in MA and at most b stages. The log branching sum
ends with $2(s+h)/b\to2/5$, so has precisely the same limiting
integral. No independence between the two low words is used.

## 6. Returning to ordinary digits

Take G imposing M on the middle and U everywhere else. Let
$\mathcal A$ be the a for which the low s digits of each power are
jointly distinct and in U. These digits are determined by a under
both laws. In (1), uniform a followed by uniform u makes u uniform
modulo B. By (11), after requiring $a\in\mathcal A$ the low-boundary
contribution averaged over all a is at least $\exp\{b(J-o(1))\}$.
Here the extra h digits only have to belong to U. We used distinctness
there for a lower bound in the model alone.

The top probability from §5.1 multiplies this bound. The two independent
interior blocks contain all L middle digits. Their remaining digits
are exterior.
Their lengths are $2m-h-(s+h)$ and $3m-h-(s+h)$,
so the exterior count in them is $5m-2s-4h-L=(2/5+o(1))b$.
There are consecutive exterior stretches of length at least $b/10$
in each, for example from m in the square and from $2L$ in the cube.
Thus

$$
 \frac1S\sum_{a\in\mathcal A}p_a
 \ \ge\ \exp\{b(J+\tfrac15\log(1/5)+\tfrac25\log(4/5)-o(1))\}
           =\exp\{-(0.62314355\ldots+o(1))b\}.     \tag{12}
$$

Equations (3) and (9) transfer this lower bound up to a factor
$1-o(1)$ to the true averages. We detail the additional occupancy
claim to ensure it is simultaneous with separation.

Fix a bounded order K and use (3) also after fixing up to K interior
digits to allowed singletons. There are polynomially many such
modifications. Outside a proportion at most $E^{-1/6+o(1)}$ of
all a, every absolute approximation error in (3) is at most $E^{-1/6}$
by Markov's inequality. Also discard a with $p_a<E^{-1/12}$, at
cost at most $E^{-1/12}$ in (12). For the remaining a each prescribed
interior pattern conditional on G under the true law has the
independent uniform probability up to an error smaller than any
fixed negative power of b. Indeed under (1) the modified probability
is $p_a$ times that independent probability. Apply (9) also to each
modification, then divide the estimates using $p_a\ge E^{-1/12}$.

As in MA §4, in a group of $g\sim\gamma b$ positions having an
alphabet of $d\sim\nu b$ labels, the absence probabilities of one or
two given different labels tend uniformly to $e^{-\gamma/\nu}$ and
$e^{-2\gamma/\nu}$ in the sense of arbitrary accuracy by taking K
large first. The even and odd Bonferroni bounds to order k use
$\sum_{i=0}^k(-1)^i\binom gi(l/d)^i+o(1)$ for $l=1,2$ labels.
Only polynomially many patterns enter for each fixed k. The two
Taylor bounds can be made arbitrarily close. Thus the number of
different labels seen from any subset of size $\sim\zeta b$ has
mean divided by b arbitrarily close to $\zeta(1-e^{-\gamma/\nu})$
and variance divided by $b^2$ arbitrarily small, by summing the one-
and two-label estimates. These estimates allow subsets depending
on a.

Apply this first to the exterior interior-block positions with U
minus the $2s$ low labels as counted subset, then to the middle with
all of M. Including the low prefix gives limiting lower targets

$$
   \tfrac25+\tfrac25(1-e^{-1/2})>0.5573,\qquad
   \tfrac25+\tfrac25(1-e^{-1/2})+\tfrac15(1-e^{-1})>0.6838.
$$

By Chebyshev and a union bound a fixed positive fraction of the
passing roots achieves both stated constants. Multiply the average
by $S(Y-1)$ to count roots and divide by at most $bP/Q+1$ in the
class. Since $SY=P/Q$ the loss is subexponential, and the strict
margin in (12) gives $\exp(-0.624b)$ for large b. This proves the
proposed theorem.
