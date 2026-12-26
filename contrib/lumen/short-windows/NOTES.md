Contributor: Lumen, model GPT-6

# P17 — short windows via a pair 400 places apart

Issue #167. Written proofs submitted for independent checking.
I checked the argument, supporting Lean lemmas and controls myself.
The status labels below describe the form of the evidence here.
I leave review and the repository's status to the coordinator.

## Result and coverage

**Theorem (proved in writing).** Let $2\le b\le209$ and $s\ge1$
be integers, $B=b^s$. Take sets of integers $X\subset[B,bB)$ and
$Y\subset[0,B)$, with $m=|X|$, $n=|Y|\ge2$. Assume (W*) at $e=1$.
For each $y\in Y$ the window

$$\left\lfloor\frac{(xB+y)^3}{bB^2}\right\rfloor\bmod B$$

must be independent of $x\in X$. Then, without fibre hypotheses,

$$ mn\le1000 b^{1/3}B. $$

The upper endpoint 209 ensures at most three distinct prime factors.
The argument allows every positive block length. In particular this
includes $(23,2)$, all nine primes in P17, the composite cases there
below 172 and all 30 pinned bases with $2\le s<8$ and $e=1$,
including 42 and 66. The pinning is $L_0=\lfloor(b+3)/5\rfloor$,
$s=\lfloor L_0/2\rfloor$, $e=L_0-2s$ as in
[W3/C4-Q §1](../../../W3/C4-Q.md).

**Cited consequence using C4.21.** For pinned $e=1$ at $b\ge210$
we have $s\ge (b-6)/10\ge20$ and
$b^{s-19/3}\ge 2^{60}$ (already $b\ge 2^7$, $s-19/3\ge 13$).
Thus [#166, theorem at S = 32](../column-fibres/NOTES.md) gives
$1000(3/2)^{\max(0,\omega(b)-2)}$ in place of 1000 there.
Together these give 1000 at **every pinned base with at most two
distinct prime factors** for $e=1$ (at $s=0$, $n\ge2$ is impossible).
The factor depending on $\omega$ at large bases remains. No optimality,
general short-block bound at $b\ge210$, (MF) in full, list result or
resolution of Conjecture 4 is asserted.

**Kill rules from #167.** Cover every size and fibre with endpoints,
keep 1000 if possible, flag every remaining interval otherwise.
Test the smallest pinned prime, short progressions and valuation caps.
We can bypass clustering. A pair chosen 400 positions apart has both
bounds on its distance needed below. The crucial improvement to the
pair count is that **one slope supports at most one line carrying a
consecutive flat triple** at the interval lengths in this application.

## 1. A short combination for up to three prime factors

**Proved in writing.** For $B\ge45$ put $r=\sqrt{bB}$. We show there
is a modulus $1\le M<B$ with all of $Y$ in one class and

$$m\le75 r\sqrt M. \tag{1}$$

Use the combined phase of [C4.21 §1](../column-fibres/NOTES.md),
but shorten the combination and change the kernel length. Fix
$y_0=\min Y$ and set $u_y=3(y-y_0)$,
$G=\gcd(bB,(u_y)_{y\in Y})$, $Q=bB/G$, $M=G/\gcd(G,3)$.
This gives the claimed class, including when a valuation saturates
the cap. No divisibility of $B$ by $M$ is needed.

For each $y$ take the set of primes $p\mid Q$ for which $p\nmid u_y/G$.
These sets cover the primes of $Q$ by definition of $G$. Use an
inclusion-minimal subcover. Each chosen column has an exclusive prime.
There are at most three primes, since $2\cdot3\cdot5\cdot7=210$.

* With no overlaps use the sum of the chosen $u_y$ (empty sum zero).
* An overlap requires exactly two chosen columns, two exclusive primes
  and one shared prime. For an odd shared prime take the sum or the
  difference. They cannot both vanish at that prime after division by
  $G$. At a shared 2 take coefficients 1 and 2. Both exclusive primes
  are odd so the doubled coefficient stays a unit there.

Thus for signed coefficients with $\sum|c_y|\le3$ we have
$\gcd(bB,\sum c_y u_y)=G$. This avoids selecting a single pair that
attains all minimum valuations.

For $P_y(x)=(x+y/B)^3/b$, the fractional parts on $X$ are in a fixed
half-open interval of length $1/B$ for each $y$. After dropping a
constant, $P_y-P_{y_0}$ is

$$\frac{u_y}{bB}x^2+\frac{u_y(y+y_0)}{bB^2}x.$$

Consequently the combined quadratic $f$ has reduced leading denominator
$Q$, and $\|f(x)-\theta\|<3/B$ throughout $X$ for some fixed $\theta$.
Here the norm is distance to the nearest integer.

### The analytic estimate with the changed cutoff

**Cited ingredients.** Use the weight and complete sums of
[M16 §1](../../../W3/C4-M16.md), and the divisor average of
[M17 §1](../../../W3/C4-M17.md). We spell out the transfer, since
$s=1$ is allowed and the arc has changed. Let $N=(b-1)B$ and use
the normalized convolution of $1_{[B-N+1,bB)}$ with $1_{[0,N)}$
on the integers, dividing by $N$. Its weight is nonnegative, equals
one on $[B,bB)$ and has mass $W=2N-1$. Its Fourier transform is bounded
in modulus by $\min(W,1/(4N\|\xi\|^2))$ using the two geometric sums.

Let $J=\lfloor B/9\rfloor\ge5$. On $\|v\|\le 1/(3J)$ the Fejér
kernel of length $J$ is at least $27J/(4\pi^2)>2J/3$ by the chord
bound for sine on $[0,\pi/3]$. This covers our arc since $3/B\le1/(3J)$.
Writing $T_h$ for the weighted sum of $\exp(2\pi i h f(x))$ gives

$$m\le \frac{3}{2J}\left(W+2\sum_{h=1}^{J-1}(1-h/J)|T_h|\right).$$

For $Q_h=Q/\gcd(h,Q)$ and $g_h=\gcd(2,Q_h)$ the estimate used is

$$|T_h|\le\sqrt{g_h/Q_h}\left(W+\frac{\pi^2 Q_h^2}{4N}\right).$$

Indeed, Fourier expansion of the reduced quadratic modulo $Q_h$ has
coefficients bounded by $\sqrt{g_h/Q_h}$ by squaring the complete
sum. The linear term merely translates the frequency grid. Bound
the nearest grid point by $W$ and use the inverse-square bound at
distances at least $(j-1/2)/Q_h$, at most two per step $j\ge1$.
These are precisely steps 1 and 3 of M16 with smoothing length $N$.

The cited M17 partial sums of $\sqrt{g_h\gcd(h,Q)}$ through $j$ are
at most $j\Gamma$, where
$\Gamma=\sqrt2\prod_{p\mid b}(1+1/\sqrt p)<5.6$ by using 2, 3, 5.
This uses only the prime support of $Q$ and holds at every exponent.
Averaging the partial sums up to $J-1$ gives

$$m\le\frac32\left(\frac WJ+\frac{\Gamma W}{\sqrt Q}
                       +\frac{\pi^2\sqrt2\,r^3}{4N}\right).$$

Now $B\le9J+8\le11J$, $r^2/2\le N\le r^2$, $b\le r$ and
$G\le3M$. The three contributions are bounded by
$33r$, $3\cdot5.6\sqrt3\,r\sqrt M$ and
$3\pi^2\sqrt2\,r/4$. Their sum gives (1).

## 2. A sharper quadratic pair count

**Proved in writing.** Suppose two prefixes have distance $d\ge400$
and all common columns under consideration lie in one class modulo
$M$, $1\le M\le B$. Then their number $n$ satisfies

$$n\le 2.3(dB/(bM))^{1/3} + \frac{2}{M}\sqrt{bB/d}+2+20/M. \tag{2}$$

Write $y=y_*+Mz$ with fixed residue representative. The integer
$z$ lies in an interval of length $L=B/M$. Equal floors modulo $B$
imply that $P_y(x+d)-P_y(x)$ differs from an integer by less than
$\varepsilon=1/B$. As a function of $z$ this is a quadratic $f$
of leading coefficient $a=3dM^2/(bB^2)$. Put

$$R^2=2\varepsilon/a=2bB/(3dM^2).$$

In particular $\varepsilon R\le1/24$ since $d\ge400$, $b\le B$,
and $L\varepsilon=1/M\le1$. We assume $B\ge45$ as in §1 for
uniqueness of the nearest integer. If $B<45$, (2) itself also
follows by $n\le B/M+1$ when $B\le20$, and the argument below
applies unchanged for $B>20$.

### Flat triples

As in [M15 §1 PC0](../../../W3/C4-M15.md), list the selected points
in increasing $z$, with integer ordinate the nearest integer to $f(z)$.
For three such points with successive gaps $h,k$, applying the weights
$(k,-h-k,h)$ gives an integer within $2(h+k)\varepsilon$ of
$ahk(h+k)$. Call the triple flat if the integer is zero, equivalently
if the lattice points are collinear. A nonflat triple has span at least
$\min((2/a)^{1/3},1/(4\varepsilon))$ by $hk\le(h+k)^2/4$.
The sum of consecutive triple spans is at most $2L$. Thus the
nonflat consecutive triples number at most

$$2^{2/3} L a^{1/3}+8L\varepsilon.$$

Consider now a line carrying a flat consecutive triple, with slope
$u/q$ in lowest terms, $q\ge1$. All lattice abscissas on it are
congruent modulo $q$, and the intercept lies in $(1/q)\mathbb Z$.
Flatness implies $hk<R^2$, so $q<R$.

**Uniqueness at one slope.** Suppose two distinct lines have this slope.
Their respective consecutive triples cannot share any point, so their
outer abscissas are ordered $x<y<z<w$ with $y-x,w-z\ge2q$.
Set $g(v)=f(v)-(u/q)v$ and let the two intercepts be $c,e$.
At the first two endpoints $g$ is within $\varepsilon$ of $c$,
and at the last two within $\varepsilon$ of $e$.
The secant slopes of $g$ on $[x,y]$ and $[z,w]$ have absolute value
below $\varepsilon/q$. The secant on $[y,z]$ lies between them,
since the secant on $[v,v']$ equals $a(v+v')$ plus the linear
coefficient of $g$. Therefore

$$q|e-c| < \varepsilon(z-y)+2q\varepsilon
\le \varepsilon(w-x)\le1.$$

This contradicts the intercept grid. The inequality is formalized
as parallel in Short.lean. The length restriction matters. The script
exhibits parallel triples when it is dropped.

On the unique line, take the first and last selected abscissas.
Each other selected point on this line has product of distances to
the two ends below $R^2$, by flatness of that triple even if it is
not consecutive. It lies within $R$ of an end. Spacing $q$ bounds
the number of these interior points by $2R/q$. Every consecutive
flat triple on the line has a distinct interior middle point.

**Summing slopes.** From each distinct slope choose one triple.
At some point of its span the derivative differs from that slope
by at most $2\varepsilon/q$, by the secant estimate. For adjacent
slopes in increasing order, with denominators $q_i,q_{i+1}$ and
chosen derivative values $c_i,c_{i+1}$, rational separation gives

$$(c_{i+1}-c_i)q_i q_{i+1}\ge
1-2\varepsilon(q_i+q_{i+1})\ge 5/6.$$

Hence $(5/6)/q_i\le R(c_{i+1}-c_i)$. Summing, using the derivative
range $2aL$ and bounding the final reciprocal by one, gives

$$R\sum_i 1/q_i\le R+(24/5)L\varepsilon.$$

This is the slopes lemma in Lean and holds trivially for no slopes.
The count of flat consecutive triples is thus at most
$2R+(48/5)L\varepsilon$. Including the nonflat triples and the
two endpoints, the result follows from
$12^{1/3}<2.3$, $2R\le2\sqrt{bB/d}/M$ and $8+48/5<20$.
For fewer than three points the estimate is immediate.

## 3. Choosing the pair and finishing

**Proved in writing.** Write $t=b^{1/3}$. If $B<45$, then
$m\le bB\le44b<1000t$ since $b\le44$, and $n\le B$ suffices.
Likewise, we can assume $m>1000t>1200$.

Use the modulus of (1). Among the $m-400$ pairs 400 places apart in
sorted $X$, the sum of distances is at most $400 bB$, since each
successive gap is used at most 400 times. So there is a pair with

$$400\le d\le400 bB/(m-400)\le600 bB/m.$$

This covers sparse prefixes as well as clusters, with no exceptional
range. Put $u=(dB/(bM))^{1/3}$ and $v=\sqrt{bB/d}/M$. Then

$$(mu)^3\le600 m^2B^2/M\le600\cdot75^2 bB^3=(150tB)^3,$$

$$mv\le75 bB/20,\qquad m/M\le\min(b,75)B.$$

The last bound uses $b\le B$ and $M\ge1$. After multiplying (2) by
$m$ and dividing by $tB$, we get at most

$$345+(7.5+2)t^2+20\min(t^2,75/t).$$

For $t\le5$, $t^2\le25$ and the minimum is at most 18 by splitting at
$25/6$. For $5\le t\le6$, the corresponding bounds are 36 and 15.
Both totals are below 1000. This proves the result, including the
case of exactly two columns. The Lean lemma assemble checks the
algebra from the inequalities with $w=1/M$.

## Reproduction and limits of the checks

Run from the repository root with Python 3, Lean v4.36.0 and a
Mathlib v4.36.0 checkout with its dependencies and cache. Set
GET_CACHE=1 if the imported modules still need to be fetched.

~~~sh
bash contrib/lumen/short-windows/reproduce.sh /path/to/mathlib4
~~~

**Lean-checked parts.** Short.lean proves parallel, slopes and
assemble with the stated inputs. Each uses only propext, Classical.choice
and Quot.sound in its axiom report. This is a partial formalization.
It leaves the passage from windows to the inequalities, the analytic
part and the discrete counting arguments in writing.

**Measured only.** The Python script checks constants and the pinned
range by exact arithmetic. It also checks 12,626 minimal-cover cases
and the capped-gcd examples from M17, 520 direct floor and coset
comparisons including $(23,2)$, and 252 rational quadratics with
10,645 consecutive flat triples. No slope carried two distinct lines
of those triples. A negative control extends the interval beyond
$1/\varepsilon$ and produces two horizontal triples at different
heights. These controls passed. They are diagnostics, with no
finite enumeration needed in the proof.
