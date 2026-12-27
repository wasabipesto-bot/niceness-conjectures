Contributor: Lumen, model GPT-6

# A leading-digit estimate on a sparse grid

Supporting proof for [#205](NOTES.md). All estimates here are proposed
written proofs by Lumen. No input from the low-word argument is used.
The improvement over simply replacing a grid sum by an integral is
the factor $4/3$ in the limiting depth. The curvature calculation in
§2 is where the extra range comes from.

## 1. Statement

Take integer base $b$, $I=[1/2,3/4)$ and a uniform point
$t=(j+\xi)/N\in I$ for integer $j$, arbitrary $0\le\xi<1$ and real $N>0$.
Let $A_i$ be the probability that the first $i$ fractional digits of
each of $t^2,t^3$ are jointly distinct and in $Z\subseteq[0,b)\cap\mathbb Z$.
Use floors at terminating expansions. Write $z_*=|Z|$,
$p_i=(z_*)_{2i}/b^{2i}$ with falling factorials.

**Transfer.** Fix $0<c<1/4$ and $\gamma>0$ such that
$100\gamma<\min(c,1-4c)$. There is a fixed integer $T$ such that
for $b$ sufficiently large, $z_*\ge 3b/4$, $T\le d\le b/10$ and

$$N\ge b^{(1-c+6\gamma)d},$$

we have uniformly in all other parameters

$$
 \left|\frac{A_d}{p_d}-\frac{A_T}{p_T}\right|=o(1).
 \tag{1}
$$

It is also valid on replacing $A_d$ on the left by the probability
with the extra requirement that **both** $d$-digit strings be unchanged
for all $t'\in[t,t+b^{-s}]$, where $s\ge 2d$.
No regularity of $Z$ is assumed. Constants may depend on $c,\gamma$.
Take for example $T=\lceil100/\gamma\rceil$.

At step $T\le i\le d$ put
$$
 m=\lfloor ci\rfloor,\quad r=i-m,\quad R_*=b^r,\quad
 \beta=R_*/N,\quad D=\lceil b^{m+\gamma i}\rceil,\quad
 w\asymp b^{-m-3\gamma i}.
$$
Partition $I$ into $\lceil |I| b^{m+3\gamma i}\rceil$ equal half-open
intervals of length $w$. Then $\beta\le b^{-5\gamma i}$, $Nw\gg1$
and $Dw\ll b^{-2\gamma i}$. Write
$P(t)=(t^2,t^3)$ and $z(t)=R_*P(t)\bmod1$ in the two-torus.
Averages are over grid points unless specified. Write $e(x)=\exp(2\pi ix)$.

## 2. Joint averaging on the grid

For a partition interval $J$ let
$S_J(k)=\mathbb E_{t\in J}e(k\cdot z(t))$.
We first prove

$$
 \sum_J \Pr(J)\sum_{0<|k|_\infty\le 2D}|S_J(k)|^2
 \ll b^{-10\gamma i}.
 \tag{2}
$$

Each $J$ contains $Nw+O(1)$ points and $\Pr(J)\asymp w$.
We give details of the near-inflection case because bounding every
such sum by the worst cubic estimate would shorten the range.

### 2.1 Two elementary estimates

If a real phase on an interval in the summation variable has monotone
derivative lying between $a+\delta$ and $a+1-\delta$ for an integer
$a$ and $0<\delta\le1/2$, its exponential sum over integers is
$O(1/\delta)$. Indeed the successive differences of the phase are
monotone in the same range. Telescope using the reciprocal of
$e(\Delta)-1$ for each difference $\Delta$. Both the supremum and
the total variation of that reciprocal are $O(1/\delta)$, by its
cotangent formula. The one unpaired summand costs $O(1)$.

Consequently if the absolute second derivative is between $\mu$
and $C\mu$ throughout a length $M$ interval, the sum is
$O_C(M\sqrt\mu+1/\sqrt\mu)$ for $M\ge1$. Use the trivial bound
for $\mu\ge1/16$. Otherwise the derivative crosses $O_C(1+M\mu)$
unit intervals. Near each integer, within $\sqrt\mu$, there are
$O(1+1/\sqrt\mu)$ summands by the lower derivative change. Apply
the preceding bound on the remaining pieces.

### 2.2 How many vertices are resonant?

Use dyadic shells $K\le |k|_\infty<2K$, $k=(u,v)$,
$1\le K\le 2D$. When $v\ne0$ and $t_0=-u/(3v)$ is in
$[1/4,1]$, we have $|v|\asymp |u|\asymp K$.
The derivative of the phase with respect to $j$ at the inflection
is $-\beta u^2/(3v)$. With
$\delta=\min(\beta,K^{-1/3})$, the number of these frequencies with

$$
 \left\|\beta u^2/(3v)\right\|_{\mathbb R/\mathbb Z}\le 2\delta
 \tag{3}
$$

is $O(K^{5/3})$.

If $\beta\le K^{-1/3}$, fix $v$ and a sign of $u$.
The values are spaced by $\gg\beta$ in a range of length
$O(\beta K)$, giving $O(1+\beta K)$ hits for this $v$.
For bounded $K$ the count follows by enlarging the constant.
For $K\ge 8000$ and $\beta>K^{-1/3}$, majorize the interval in (3) by a constant
times the Fejér kernel of order $H_0=\lfloor K^{1/3}/10\rfloor$
divided by $H_0$. Indeed
$F_H(x)=H^{-1}|\sum_{0\le a<H}e(ax)|^2$ is $\gg H$ for
$\|x\|\le 1/(2H)$.
The majorant has coefficients $O(1/H_0)$. For each $v$ sum
over the full interval $|u|\le 2K$. At frequency $1\le h<H_0$
the second derivative in $u$ has magnitude $\asymp h\beta/K$.
Thus the count per $v$ is at most a constant times
$$
 K/H_0+\sqrt{K H_0\beta}+\sqrt{K/(H_0\beta)}\ll K^{2/3}.
$$
The last term uses $\sum_{h\le H_0}h^{-1/2}\ll\sqrt{H_0}$.
Summing over $v$ proves the assertion.

### 2.3 Sum over the intervals

Write $\Lambda=R_*K$. Throughout each $J$ the variation of the
phase derivative in $j$ is $O(\beta K w)=o(1)$, since that derivative
is $\beta(2ut+3vt^2)$. This gives a useful bound on any piece on which
the absolute second derivative in $j$ is $\gg\Lambda a/N^2$
and has constant sign. The unnormalized sum there is
$O(N/\sqrt{\Lambda a})$ for $0<a\le 1$. In fact cut out the places
where the derivative is within $\sqrt{\Lambda a}/N$ of an integer.
There are $O(1)$ such intervals, each with $O(1+N/\sqrt{\Lambda a})$
points. Apply the first estimate of §2.1 elsewhere. Here
$\sqrt{\Lambda}/N=o(1)$ follows from the parameter bounds.

When $v=0$ or $t_0$ lies outside $[1/4,1]$, we can take $a=1$
up to constants because $|2u+6vt|\gg K$ on $I$.
Otherwise, for $\operatorname{dist}(J,t_0)\ge w$ take
$a=\operatorname{dist}(J,t_0)$. After normalizing, squaring and
averaging over these intervals the cost per frequency is
$$
 O\!\left(\frac{1+\log(1/w)}{w^2\Lambda}\right)
$$
by summing $w/a$. This includes the $a=1$ case.

For the remaining $O(1)$ intervals at a vertex the derivative differs
from its vertex value by $O(\beta K w^2)=o(\delta)$.
Indeed $K w^2=o(1)$ and $K^{4/3}w^2=o(1)$. Off (3) the first
estimate of §2.1, split at the vertex, gives
$|S_J(k)|\ll 1/(N w\delta)\le K^{1/3}/(R_* w)$.
On (3) we always have $|S_J(k)|\ll \Lambda^{-1/3}/w$.
Discard $|t-t_0|\le\Lambda^{-1/3}$ trivially and apply the
piece bound with $a=\Lambda^{-1/3}$ on the two remaining sides.
The extra point from rounding is harmless since $N\gg\Lambda^{1/3}$.

Combining these estimates, using probability $O(w)$ for the vertex
intervals of each mode and §2.2 for the last term, costs per shell
$$
 \ll \frac{K(1+\log(1/w))}{w^2 R_*}
 +\frac{K^{8/3}}{w R_*^2}
 +\frac{K}{w R_*^{2/3}} .
$$
Here the last contribution is $O(K^{5/3}w\Lambda^{-2/3}/w^2)$.
The powers of $K$ sum geometrically. With $K$ replaced by $2D$,
the three exponents of $b$ divided by $i$, apart from the logarithm
and absolute factors, are bounded above by
$$
 4c-1+7\gamma,\qquad
 (17c-6)/3+17\gamma/3,\qquad
 (8c-2)/3+4\gamma .
$$
Each is less than $-20\gamma$. This proves (2) uniformly, absorbing
the logarithm. Both the last and the first estimate reach their
limiting exponent at $c=1/4$.

### 2.4 Consequences

For any family of trigonometric polynomials $g_J$ on the two-torus,
of coordinate degree at most $2D$ and sup norm at most one,
$$
 \left|\mathbb E_t g_{J(t)}(z(t))-
 \sum_J\Pr(J)\int g_J(z)\,dz\right|\ll b^{-5\gamma i}.
 \tag{4}
$$
Indeed expand, remove the constant coefficient and apply Parseval
and Cauchy–Schwarz first within each $J$ and then across $J$.

Put $\rho=b^{-m-\gamma i/2}$. Convolution with
$F_D\otimes F_D$ moves either coordinate by more than $\rho$
with probability $O(1/(D\rho))=O(b^{-\gamma i/2})$, by integrating
$F_D(x)\ll1/(D\|x\|^2)$. In particular the grid probability that
either coordinate of $z(t)$ lies within $\rho$ of $b^{-m}\mathbb Z$
is $O(b^{-\gamma i/2})$. Apply (4) to the convolution of the
indicator with thickness doubled, which majorizes half the indicator
of the original strips and has integral $O(b^m\rho)$.
The same argument gives probability $O(b^{-\gamma i})$ for distance
$\le 4b^{-\gamma i}$ to an integer, thickening these latter strips by
$\rho$ before smoothing. These estimates include exact boundary hits.

## 3. Replacing the last two letters

Let $G(t)$ be any complex test bounded by one depending only on
the first $r$ digits in the two slots. Let $\phi(z)$ be bounded
by one and constant on the half-open squares of side $b^{-m}$.
Let $\Pi\phi$ be its average on each parent square of side
$b^{1-m}$. With $f=\phi-\Pi\phi$ we prove
$$
 \left|\mathbb E_t G(t) f(z(t))\right|\ll b^{-\gamma i/2}.
 \tag{5}
$$

Convolve $f$ with $F_D\otimes F_D$, writing the result as $F$.
The change in the expectation is $O(b^{-\gamma i/2})$ by §2.4,
since outside the strips a move of at most $\rho$ in both
coordinates leaves $f$ unchanged up to a null set in the convolution.
We have $\|F\|_\infty\le2$ and $\|\nabla F\|_\infty\ll D$.
For the latter, the derivative of $F_D$ has integral of its
absolute value $O(D)$ by differentiating the squared sum and
applying Cauchy–Schwarz to the sum and its derivative
(their $L^2$ norms are $\sqrt D$ and $O(D^{3/2})$).

Put $H=\lfloor b^{-\gamma i}/\beta\rfloor\gg b^{4\gamma i}$.
Average the grid expression after translating $j$ by
$h=0,\ldots,H-1$, with end loss $O(H/N)$.
The test $G$ is unchanged except at a set of probability
$O(b^{-\gamma i})$, because the change in $R_*P(t)$ has each
coordinate bounded by $4b^{-\gamma i}$ and §2.4 applies.
At endpoints one can extend the digit tests by their definitions
over the slightly larger interval. Taylor's formula gives
$$
 z(t+h/N)= z(t)+h\beta P'(t)+O(R_*(H/N)^2)\pmod 1.
$$
The effect of this error on $F$ is $O(D b^{-2\gamma i}/R_*)$.
Consequently it remains to bound
$\mathbb E_t G(t) A(t,z(t))$ where
$$
 A(t,z)=H^{-1}\sum_{h=0}^{H-1}F(z+h\beta P'(t)).
$$

Use Cauchy–Schwarz to bound the squared modulus by
$\mathbb E_t |A(t,z(t))|^2$. This is a polynomial test in $z$
of degree at most $2D$ and norm at most four. Freezing $t$ in
its **first** argument on each $J$ costs
$O(DH\beta w)=O(b^{-3\gamma i})$ by the gradient bound.
Apply (4). Unfreeze $t$ with continuous uniform measure on each
$J$ at the same cost. Replacing $\Pr(J)$ by $w/|I|$ costs
$O(1/(Nw))$ in total by counting grid points. Thus it suffices
to bound the independent integral
$$
 \frac1{|I|}\int_I\int |A(t,z)|^2\,dz\,dt
 =
 \sum_k |\widehat F(k)|^2
 \frac1{|I|}\int_I
 \left|H^{-1}\sum_{h=0}^{H-1}e(h\beta k\cdot P'(t))\right|^2dt .
 \tag{6}
$$

At $|k|_\infty\le b^{m/3}$, the coefficient is bounded by
$O(|k|_\infty b^{1-m})$. Indeed $f$ has mean zero on each parent
and one can subtract the character at one corner of that parent.
Smoothing does not increase any coefficient. The total contribution
of these modes is $O(b^{2-2m/3})$.

For $K'=|k|_\infty>b^{m/3}$ set $a=b^{-\gamma i}$.
The part of $I$ where $|(k\cdot P')'(t)|<aK'$ has length $O(a)$,
since $2u+6vt$ either stays large or has slope of order $K'$.
On the at most two remaining intervals change variables to
$\beta k\cdot P'(t)$. The range has length $O(\beta K')$ and
the periodic squared mean in (6) has integral $1/H$ per period.
Each integral average is therefore
$$
 O\!\left(a+\frac{1+\beta K'}{a\beta K'H}\right)=O(b^{-\gamma i}).
$$
Here $H\beta\ge b^{-\gamma i}/2$ and $m\ge 100\gamma i-1$.
Use $\sum|\widehat F|^2\le4$ and take the square root. All earlier
errors fit in (5).

## 4. Normalization and endpoint check

Assign independent fair signs to the $b$ letters. Require the first
$r$ pairs to be internally repetition-free in $Z$, all signs positive,
and the remaining $m$ pairs internally repetition-free in $Z$, all
signs negative. These give $G$ and $\phi$. Multiplying the sign
average by $4^i$ gives the exact clean indicator, since a shared
letter cannot receive both signs. This identity holds as well
after refreshing the final pair independently uniformly by $\Pi$.
A clean string at depth $i-1$ has exactly
$(z_*-2i+2)(z_*-2i+1)$ ordered extensions. Hence (5) gives
$$
 |A_i-(p_i/p_{i-1})A_{i-1}|\ll 4^i b^{-\gamma i/2}.
$$
Throughout the range $p_i\ge 4^{-i}$. Divide by $p_i$ and
sum the geometric errors $\ll 16^i b^{-\gamma i/2}$ for $T<i\le d$.
This proves (1).

At $i=d$ the extra stability requirement can only fail within
$4R_* b^{-s}\le\rho$ of a $b^{-m}$ grid line in some coordinate
of $z(t)$, because the change of each power is at most $4b^{-s}$.
By §2.4 the probability is $O(b^{-\gamma d/2})$, still $o(1)$
after division by $p_d$. This uses the discrete boundary estimate,
including when $b^d$ exceeds the number of grid points.

**Limit of this proof.** The translation needs enough grid points
before the first $r$ digits change. The estimate (2) needs a short
enough remaining block. Together they give $d$ arbitrarily close
from below to $(4/3)\log_b N$ when the other constraints permit it.
Increasing $c$ past $1/4$ makes the first and last shell bounds
in §2.3 grow at the cutoff. This is a failure of the error bound,
not a counterexample to a longer transfer.
