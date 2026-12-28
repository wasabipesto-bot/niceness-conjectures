Contributor: Lumen, model GPT-6

# Sampling the prefix for a given marker vector on family G

Issue #217, OPEN A and 2(g), base bcb65f3a.
I wrote the argument and ran the checks in §9. Submitted
for independent review. This is a **proposed written result**
conditional on the C4.37 and C4.38 inputs specified in §3.
Lean covers finite parts of the probability and digit arguments.

## 1. Statement and limits

Use [C4-QS §1–3](../../../W3/C4-QS.md), in the case
$$
 10\mid b,\quad s=b/10,\quad B=b^s,\quad b=PQ,\quad
 (P,Q)=1,\quad P\ge3,\qquad \log P=o(\log b).
$$
In particular $P$ may be fixed. Use the **homogeneous**
prefix modulus $M_x=P^{2s}$ of family G. Given any residue
$r\bmod(b-1)$, use the grid
$$
 \mathcal X=\{x:M_x\mid x,\ x\equiv r\bmod(b-1),\
                u=x/B\in I=[1/2,199/200)\}.
$$
Write $H(x)$ for the first $s$ digits of each of $(xB)^2,(xB)^3$,
concatenated, and $D(x)$ for the two pinned common lists at
$xB,xB+B-1$, capped individually at $s$. Membership and
intersection of lists refer to the sets of their letters.

**Proposed theorem.** For all sufficiently large such bases one
can deterministically construct in polynomial time a background
$Z$ of size $(3/4+o(1))b$ and $d=\lfloor b/100\rfloor$ distinct
markers outside $Z$. In fact *any* such $d$ markers outside the
constructed $Z$ work. For every subset $A$ of the markers,
there is a polynomial-time randomized trial with output FAIL
or $x\in\mathcal X$ satisfying
$$
 D(x)\text{ has no repeat},\qquad
 A\subseteq D(x)\subseteq Z\cup A .
 \tag{1}
$$
Success probability is at least $2^{-o(b)}$ **for every vector**
with the same public data, uniformly in the residue. The trial
also requires $H$ to have no repeat and to use only $Z\cup A$.
The whole endpoint interval is in the full-length band. This
gives (P1)–(P3) of Proposition E in this regime. As one explicit
choice for each large desired dimension $d'$, take $P=3$ and
$b=90\lceil 100d'/90\rceil+30$ and restrict to $d'$ markers.
This has $b=\Theta(d')$ and $3\nmid Q$.

**Remaining problem.** No suffix sampler follows. The suffix
must work with this background and the same markers. In particular
the example with $P=3$ only illustrates the prefix statement.
The bases and translate in C4.42 do not give these hypotheses.
The bound incurs an exponential cost in the number of levels
beyond grid resolution. When $\log_b P$ is bounded below, this
can be exponential in $b$. There is no inference of Proposition E
as a whole, an OV reduction, or a decision of Conjecture 4.
The threshold is unevaluated and the polynomial for constructing
$Z$ has very high degree.

### Strategy

1. Place the requested markers in specified **interior** square
   slots, in any order. The ideal cost includes a factorial, so
   it is at worst exponential in $b$ even for linearly many markers.
2. Draw on the true grid, refining a pair of already fixed words
   by **two** positions at a time. At a marker step we can look
   at the count for each possible second square digit separately.
   The first square digit can still vary. The background can be
   made regular for these counts on all relevant lines.
3. Compare the proposal to the uniform law on **completed**
   clean points. Only upper bounds on the local fractions of
   allowed extensions are needed on typical completed paths. We
   do not need a uniform lower bound for each node, or to model
   provisional digits as independent. A moment comparison handles
   deletion of already used letters.
4. Test all undesigned levels at the end. A transfer estimate
   counts completions including those levels *before* we analyze
   the proposal. Its use avoids a random-digit assumption there.

## 2. Grid, slots and the trial

Set $N=B/((b-1)M_x)$. Because $M_x$ is a unit modulo $b-1$,
$u=(j+\xi)/N$ with arbitrary integer $j$ in the band and fixed
$\xi\in[0,1)$ given by $(r M_x^{-1}\bmod(b-1))/(b-1)$.
We have $N=b^{s-o(b)}$ and $|\mathcal X|=|I|N+O(1)$.
Eventually $[u,u+1/B]\subseteq[1/2,1)$, so the powers have
lengths $4s,6s$ throughout the interval, and $H$ reads the first
$s$ fractional digits of $u^2,u^3$. Always use floors, also
on boundaries. Level $j$ reads digit number $j$ in each power,
numbered starting at one.

Let $a=|A|$. Use the first $a$ even levels in $[s/3,2s/3]$
as **marker slots in the square only**. There are at least
$d$ available eventually. Every other slot including the whole
cube is a background slot. Clean through level $i$ means that
each slot belongs to its prescribed alphabet ($A$ or $Z$)
and **all** letters are distinct. Let $a_i$ count the marker slots through level $i$, and let
$n_i=2i-a_i$ count the background slots. Write $z=|Z|$ and
$$
 p_i=\frac{(a)_{a_i}(z)_{n_i}}{b^{2i}}
 \tag{2}
$$
with falling factorials. A complete clean point uses all of $A$.

Take $h$ the least even integer at least $b^{3/4}$, and $R$ the
largest even integer at most $s$ with $b^{R+4}\le N$.
Eventually $h<s/3$, $R>2s/3+2$, and $s-R=o(b)$.

**Algorithm.**

* Draw a uniform grid point. Fail unless clean through $h$.
* For $i=h,h+2,\ldots,R-2$, keep the first $i$ digit pairs
  of the current point. In that cell draw a uniform grid
  point clean through $i+2$, failing if there is none.
* Check the resulting point through level $s$ and check (1)
  directly. Fail on either violation. Otherwise return $x$.

Each draw has a polynomial implementation. Enumerate at most
$b^4$ possible extensions, which are disjoint cells. Each is
a consecutive interval of grid indices by monotonicity, with
endpoints found by binary search comparing integers. Sum the
eligible lengths and decode one uniform rank. The initial draw
works the same way. All lengths, powers and indices have
$O(b\log b)$ bits. For a positive pool of size $m$ use
$\lceil\log_2 m\rceil$ bits and reject ranks at least $m$,
allowing $b$ attempts then FAIL. This gives each desired point
at least $(1-2^{-b})/m$ and costs a factor $1-o(1)$ in all.
The proof below uses exact uniform draws until this last factor.
For small bases where the schedule cannot be formed, return FAIL.

## 3. Counting clean paths and avoiding prescribed letters

**Cited estimates.** I use the projection (5) of
[C4.37, TRANSFER §3](../paired-heads/TRANSFER.md) on the band $I$
with the extension in [C4.38 §3](../full-heads/NOTES.md).
More explicitly, use $c=.24,\gamma=.0001$ and
$T=\lceil 100/\gamma\rceil$. Then $100\gamma<\min(c,1-4c)$
and $N\ge b^{(1-c+6\gamma)s}$ eventually. At $T<i\le s$
put $m=\lfloor ci\rfloor$. In a product of two tests of norm
at most one, the first on the first $i-m$ pairs and the second
on the last $m$ pairs up to level $i$, the last pair can be
replaced by two independent uniform digits in expectation with
absolute error $O(b^{-\gamma i/2})$. The shift $\xi$ is arbitrary.
I also use the fixed-depth lower bound of C4.38 §2 on $I$ for
any alphabet of size at least $.7b$. At $T$ the continuous
estimate passes to this grid with absolute error $O(b^T/N)$
by counting intervals.

**Written deduction.** All probabilities in this section are
on the uniform grid. Write $C_i$ for the clean probability.
The signs argument applies unchanged to *slot-dependent*
alphabets. Require internal distinctness in each of the two
blocks with all first-block letters positive and all last-block
letters negative in a common independent fair coloring of
the digits. Averaging and multiplying by $4^i$ restores
distinctness across the cut, including after replacement.
Consequently
$$
 C_i=(p_i/p_{i-1}) C_{i-1}+O(4^i b^{-\gamma i/2}) .
 \tag{3}
$$
The multiplier is exact in the refreshed law since the remaining
sizes of both alphabets are prescribed. We may also impose
an event on the first two pairs throughout this recurrence.

Here $p_i\ge \exp(-C i)$ for an absolute constant $C$. Each
background factor is at least $1/2$ eventually, and before
$s/3$ these are the only factors. Thereafter the marker
factor is at least $a!/b^a\ge e^{-b}$, for example by
the series for $e^b$, and $b\le30i$. Thus after division by
$p_i$ the summed errors above any $j\ge T$ are at most
$b^{-\gamma j/4}$ eventually. Since $C_T\gg1$, we obtain
$$
 C_s\asymp p_s .
 \tag{4}
$$
In addition, conditional on cleanliness through $s$, any
event on the first two pairs of original grid probability
$o(1)$ still has probability $o(1)$ by the restricted recurrence
starting from $T$.

Let $\mathbb P_*$ denote the uniform law on the complete clean
points. Write $S_i\subseteq Z$ for the unused background after
$i$ pairs and $z_i=z-n_i$. For any $h\le i\le s$ and
$F\subseteq Z$ of size $t\le 3\lceil b^{1/8}\rceil$,
$$
 \mathbb P_*(F\subseteq S_i)
 \le (z_i/z_h)^t + O(b^{-\gamma h/5}).
 \tag{5}
$$
Indeed, in (3) require that the background through $i$ also
avoid $F$. Descending from $s$ through levels above $i$ gives
the ordinary factors, as the restriction remains entirely
on the earlier slots. At levels $i$ down to $h+1$ replace $z$
by $z-t$ in each background factor. All these multipliers
are at most the original ones, so the errors after division
by the original $p_j$ telescope with at most the same cost.
Bound the restricted mass at $h$ above by $C_h$ and use
$C_h/p_h=C_s/p_s+O(b^{-\gamma h/4})$. The relative product
between $h$ and $i$ is
$$
 \frac{(z_h-t)_{n_i-n_h}}{(z_h)_{n_i-n_h}}
 =\frac{(z_i)_t}{(z_h)_t}\le (z_i/z_h)^t .
$$
This proves (5) without any law for the used set before $h$.
In particular the error is uniform in the letters of $F$.

One other consequence will be useful. For $j>h$ and a
background slot at $j$, the conditional probability of a digit
in any specified set $V$ is
$$
 \ll |V|/b + b^{-\gamma h/5}.
 \tag{6}
$$
Use the ordinary backward recurrence to that level, then
refresh both digits with this extra restriction. The ratio
to the ordinary extension probability is at most
$|V|/(z-2s)$ by exposing the restricted background slot first.
The previous mass and errors are bounded as above.

## 4. Constructing one background for all vectors

**Written proof.** Put $\theta=1/\lceil b^{1/16}\rceil$.
The following tests model one two-level extension in the local
square coordinate $v$. Their parameters are an interval
$J\subseteq[0,b^2]$, a slope $\alpha\in[1/2,2]$, an intercept
$\beta\bmod b^2$ and a digit $e$. Consider
$$
 v=br+e+t,\quad 0\le r<b\ \text{integral},\quad 0\le t<1.
$$
Here $r$ is local to this section and is unrelated to the residue
of the prefix. Let $c,f$ be the digits of
$\lfloor\alpha v+\beta\rfloor\bmod b^2=bc+f$. For a set of
digits $S$ define
$$
 L(S)=\frac1b\sum_{r=0}^{b-1}\int_0^1
  {\bf1}_{v\in J}\,
  {\bf1}_{r,c,f\ \text{distinct in }S}\,dt .
 \tag{7}
$$
The three digits represent the first square, first cube and
second cube slots. The second square digit $e$ is left **out**
of the test, even when it is a background letter.
Thus $L$ is a nonnegative combination of triple inclusion tests
with coefficient sum at most one and at most
$|J|/b^2+2/b$ by counting whole $r$-blocks and two end blocks.

First take a finite collection $\mathcal L$ of tests. Put
both endpoints, $\alpha$ and $\beta$ on the mesh $b^{-4}$,
representing $\beta$ in $[0,b^2)$. Keep only slopes with
$$
 \|q\alpha\|_{\mathbb R/\mathbb Z}\ge 6/b
 \quad(1\le q\le\lfloor\sqrt b\rfloor).
 \tag{8}
$$
There are $O(b^{23})$ tests. Coefficients are rational and
computable in polynomial time by cutting each $t$ interval at
the finitely many crossings of integer ordinates and at the
endpoints of $J$.

For any digit $l$, let $d_l$ be the sum of the coefficients
of triples containing it. Uniformly
$$
 \sum_l d_l\le3,\qquad \max_l d_l\ll b^{-1/2}.
 \tag{9}
$$
In the first square slot it occurs for just one $r$. In the
first cube slot it can occur for $O(1)$ indices since
$(\alpha v+\beta)/b$ increases in steps of $\alpha$ with
variation at most $2/b$ at fixed $r$, and covers at most
a bounded number of periods of length $b$. In the second
cube slot two occurrences for different $r,r'$ (even at
different $t$) imply
$\|(r-r')\alpha\|\le3/b$ by subtracting the ordinates and
dividing by $b$. Thus the indices have gaps exceeding
$\lfloor\sqrt b\rfloor$, giving (9).

**Concentration calculation.** For independent inclusion bits
of any means, changing one bit changes $L$ by at most $d_l$.
The same holds for $|S|/b$ with costs $1/b$. For either test
$Y$ this gives
$$
 \Pr(|Y-\mathbb EY|\ge t)\le 2\exp(-c_0 t^2\sqrt b),
 \qquad \mathbb E(Y-\mathbb EY)^{200}\ll b^{-50}.
 \tag{10}
$$
Indeed expose the bits successively. Each conditional-mean
increment has conditional mean zero and magnitude at most its
cost. By the chord bound on the exponential its conditional
exponential moment at $\lambda$ is at most
$\cosh(\lambda d_l)\le\exp(\lambda^2d_l^2/2)$. Iterate and
optimize the exponential bound on both tails using
$\sum d_l^2\ll b^{-1/2}$. Integrating the tail against
$200t^{199}$ gives the moment estimate.

Choose inclusion probability $3/4$. The expected sum of
$((Y-\mathbb EY)/\theta)^{200}$ over all the tests and the
size test is $O(b^{23+200/16-50})=o(1)$. Fix each bit by
the lesser of the two conditional expectations. This is
a deterministic polynomial-time procedure. Expand the powers
of the degree-three polynomials, using a single factor $3/4$
per distinct unfixed bit in a monomial, and the fixed values
elsewhere. There are polynomially many rational operations,
and even products of all term denominators have polynomial
bit length. The resulting sum is below one eventually, giving
$$
 |z/b-3/4|\le\theta,\qquad
 L(Z)\le (3/4)^3(|J|/b^2+2/b)+\theta
 \quad(L\in\mathcal L).
 \tag{11}
$$
Nothing in this selection uses $A$ or a prefix. In particular
$z\ge .7b$ eventually as needed for §3. Digit membership
in $Z$ can be tabulated once. The high moment here is fixed,
unlike the moment used only in the proof below.

## 5. The background after deletions

**Written proof.** With $\mathbb P_*$ probability $1-o(1)$,
simultaneously for $h\le i\le s$ and all the tests of §4,
$$
 L(S_i)\le (z_i/b)^3 |J|/b^2+C_1\theta .
 \tag{12}
$$
The assertion holds for each requested vector with a uniform
error bound. There is no union bound over vectors.

To prove this, let $T_i$ be an independent thinning of $Z$,
keeping each letter with probability $z_i/z_h$. Set
$k=\lceil b^{1/8}\rceil$. Expand $L(S_i)^k$ with nonnegative
coefficients of total at most one. Every product corresponds to
a set of **distinct** required letters of size at most $3k$.
By (5),
$$
 \mathbb E_* L(S_i)^k \le
 \mathbb E L(T_i)^k+O(b^{-\gamma h/5}).
$$
This moment comparison is the reason we only need an upper
bound. Equivalently apply `raw` in [Proposal.lean](Proposal.lean)
with the comparison measure augmented by the error mass at
the full set. By (11) the mean $\mu$ of $L(T_i)$ satisfies
$$
 \mu=(z_i/z_h)^3 L(Z)
 \le (z_i/b)^3|J|/b^2+O(\theta)
$$
since $z_h/b=3/4+O(\theta+h/b)$. By (10) and $L\le1$, the
moment on the right is at most
$(\mu+\theta)^k+2\exp(-c_0\theta^2\sqrt b)$.
Divide by $(\mu+2\theta)^k$ for Markov's inequality.
The first term is $\le \exp(-k\theta/2)$ for large $b$.
The two error terms remain smaller than any inverse polynomial
since $k\log(1/\theta)=o(\theta^2\sqrt b)$ and $k=o(h)$.
This pays for all $O(b^{24})$ choices. No high moment with
growing order has to be computed in the algorithm.

## 6. A typical completed point

**Written proof.** We use three more properties of the uniform
complete clean law.

* **Slope.** Except with probability $o(1)$,
  $\alpha=3u/2$ has $\|q\alpha\|\ge 10/b$ for every positive
  $q\le\sqrt b$. Indeed for each $q$ the excluded set has
  length $O(1/b)$ in $O(q)$ intervals. Enlarge it to all
  two-pair cells meeting it, of individual diameter at most
  $b^{-2}$ by the square derivative. The loss in length is
  $O(q b^{-2})$ per $q$ and grid rounding costs $O(q/N)$.
  Apply the first-two-pair consequence of (4) to this union.
* **Cell size.** For each scheduled $i$ let $C$ be the real
  interval in $I$ specifying both first $i$ words at $u$,
  and write $\Delta=b^i |C^2|$, where $C^2$ is the image
  under squaring. Then $0<\Delta\le1$. Set
  $\delta=b^{-1/32}$. Except with probability $o(1)$ there
  are at most $b\sqrt\delta$ steps with $\Delta<\delta$.
  In fact such a cell either meets a band endpoint in its
  closure or has a boundary from one of the two powers within
  distance $\delta b^{-i}$ of $u$. In the second case the
  next digit in that power lies in the outer $3\delta b+2$
  letters on either end. At level $i+1$ both slots are
  background, so (6) bounds the probability by $O(\delta)$.
  The band endpoint case for any $i\ge h$ has unconditioned
  probability $O(b^{-h}+1/N)$. To avoid dividing this by
  $C_s$, enlarge just these neighborhoods to the first two
  pairs and apply (4), losing $o(1)$ overall. For the other
  cells sum the expected number of boundary events and apply
  Markov's inequality.
* **Retention.** Except with probability $o(1)$ all requested
  markers survive in $D(x)$. Take $j=\lfloor 2s/3\rfloor$.
  If the first $j$ square digits change across the interval,
  $\{b^j u^2\}\ge1-2b^{j-s}$ because its width in $u$ is
  at most $1/B$. This forces the background digit at $j+1$
  to be $b-1$. Apply (6). All other common letters are
  automatically allowed and distinct by
  [C4.39, `common_left`](../selected-masks/Selected.lean).

Call a complete clean point **good** when these three properties
and (12) hold. By (4) at least $c_2 p_s|\mathcal X|$ points
are good for some fixed $c_2>0$. These properties are for the
analysis only.

## 7. Local proposal fractions

**Written proof.** Let $q_i(x)$ be the fraction of the grid
in the parent cell $C$ of a good point that is clean through
$i+2$, with the denominator counting **all** its grid points.
The first $i$ pairs are fixed and clean. I claim, whenever
$\Delta\ge\delta$, that
$$
 q_i(x)\le(1+O(\theta/\delta))\,p_{i+2}/p_i .
 \tag{13}
$$

Use the coordinate
$$
 v=b^2(b^i u'^2-\lfloor b^i u^2\rfloor),\qquad u'\in C,
$$
whose range $J\subseteq[0,b^2]$ has length $b^2\Delta$.
The cube coordinate $b^{i+2}u'^3$ is an affine function of
$v$ up to $O(b^{2-i})$ by Taylor expansion of $(u'^2)^{3/2}$
at $u^2$. Its slope there is $3u/2$. The intercept may be reduced
modulo $b^2$ since only the next two cube digits matter. Round
the slope, intercept and endpoints to the mesh of §4. By §6
the rounded slope satisfies (8). Rounding changes the ordinate
by $O(b^{-2})$ including the Taylor error, up to multiples of
$b^2$. For each fixed second square digit $e$, the fraction in
the normalization of (7) where any floor can change is
$O(b^{-2})$. Indeed for each $r$ only $O(1)$ integers are
crossed over unit $t$ and the slope is bounded below.
Moving the endpoints costs at most $O(b^{-4})$ in that
normalization. Thus (12) bounds (7) on the actual curve by
$$
 (z_i/b)^3\Delta+O(\theta).
 \tag{14}
$$

For a given $e$ the length of the corresponding successful
part in $v$ is at most $b$ times (14), ignoring any collision
with $e$. The density $du'/dv$ varies by a factor
$1+O(b^{-i})$ on $C$ since $u'\ge1/2$. At fixed $e$ there
are $O(b)$ subintervals, using monotonicity and the bounded
slope on each unit interval. Their combined grid count divided
by $N$ differs from their $u'$ length by $O(b/N)$.
The parent count is $N|C|+O(1)$, with $|C|\gg\Delta b^{-i}$.
Consequently the contribution for this digit to the fraction
is at most
$$
 \frac1b\left((z_i/b)^3+O(\theta/\Delta)
                  +O(b^{i+2}/(N\Delta))\right).
$$
The last error inside parentheses is at most $O(b^{-4}/\Delta)$
by $i+2\le R$. This **per-digit** estimate matters when only
one marker remains.

If the second square slot is a marker, sum over the
$a-a_i$ remaining options. Otherwise sum over $z_i$ options.
The main terms are respectively $(a-a_i)z_i^3/b^4$ and
$z_i^4/b^4$. Replacing $z_i^3$ by $(z_i)_3$ or $z_i^4$
by $(z_i)_4$ changes them by a relative $O(1/b)$ since
$z_i\ge b/2$. These replacements give exactly the ratios
in (2), proving (13).

## 8. Success probability

**Written proof with finite identity checked in Lean.**
For exact uniform draws, the probability of arriving at a
particular good point $x$ before the final check is
$$
 \frac1{|\mathcal X|}
 \prod_{i=h,h+2,\ldots,R-2} q_i(x)^{-1}.
 \tag{15}
$$
Indeed the mass per surviving point is constant inside a
parent cell. Its total mass is redistributed uniformly on
the eligible children counted with their grid multiplicities.
This multiplies the point mass by the inverse of the eligible
fraction. The initial test merely discards failed points.
See `Chain.exact_mass` for the forward equation iterated on
the surviving sets. A good point guarantees nonempty pools
on its whole path.

Apply (13) except at the at most $b\sqrt\delta$ thin parents.
At those use $q_i\le1$ and $p_{i+2}/p_i\gg1/b$ since even
the last marker has one choice. Hence
$$
 \prod_i q_i(x)
 \le\frac{p_R}{p_h}
   \exp\!\left(O(b\theta/\delta+b\sqrt\delta\log b)\right).
$$
Summing (15) on good points gives success at least
$$
 c_2\,p_h\frac{p_s}{p_R}
  \exp\!\left(-O(b\theta/\delta+b\sqrt\delta\log b)\right)
$$
before the negligible cost of bounded random bits. Both $p_h$
and $p_s/p_R$ involve background factors only, each at least
$1/2$. Thus the negative logarithm of the lower bound is
$$
 O\big(h+s-R+b\theta/\delta+b\sqrt\delta\log b+1\big)=o(b),
$$
since $s-R=2s\log_b P+O(1)$. This is the required per-vector
bound. In particular the order cost $a!/b^a$ in the global
count cancels against the marker steps in the proposal.
Drawing without the vector and testing only at the end would
lack this cancellation, as in [C4.42 §7.1](../markers/NOTES.md).

The construction resolves the provisional digit issue by
refining the **two power intervals** instead of fixing another
digit of the root. In the accounting of
[C4-QE §2](../../../W3/C4-QE.md), the model for undesigned
digits is unnecessary here. This does not challenge its
conditional conclusion about the pair of samplers.

## 9. Checks and reproduction

From the repository root, with Lean and Mathlib v4.36.0, run

~~~sh
bash contrib/lumen/prefix-sampler/reproduce.sh /path/to/mathlib4
~~~

Use `GET_CACHE=1` before the command if the imports need a
cache fetch. The script checks the pinned revision, extracts
the declarations from the vendored audit as in #216, compiles
the dependencies of [Proposal.lean](Proposal.lean) and the new
file with warnings as errors and runs the Python 3 checks.
No code in #216 is imported.

**Lean-checked parts.** I checked the following statements.

* `Chain.same`, `Chain.exact_mass` and `Chain.lower` prove
  constancy within a cell, the identity (15) and its summation
  from a lower bound for the inverse product. Use the grid as
  universe, the points clean through $h+2j$ as the live set
  at step $j$ and the two strings to that depth as its code.
  Stop the sequence at $R$ by repeating the final partition.
  The forward equation specifies a weight only used on live
  points. It starts with the unnormalized surviving mass
  $1/|\mathcal X|$ per point, and sums the incoming transition
  probabilities in each cell.
* `raw` gives the raw moment comparison from the individual
  monomial comparisons, including repeated factors.
* `common_markers` uses the actual common lists of C4.39
  (the two pinned `commonTop` calls) and the full left lists.
  The marker survival hypothesis is separate, verified for the
  good points in §6 in writing.

The five axiom reports gave only `propext`, `Classical.choice`
and `Quot.sound`. The construction of $Z$, analytic estimates,
complexity and asymptotic success bound are written arguments.

**Computed controls only.** [check.py](check.py) implements the
conditional draws given a background, schedule and bit source.
It jumps across whole child intervals by monotone search.
The exact check uses $b=60,P=3,Q=20,r=0$, $Z$ all digits
except those congruent to 3 modulo 4. I deliberately used
$h=0,R=4$ and allowed one marker in the second square slot
at this small base. Neither the large-base cutoffs nor the
construction in §4 are being tested. The code compares the
pools to direct enumeration via [pinned.py](../../../W3/c4a/pinned.py),
propagates mass independently and checks (15) point by point
using rational arithmetic. The columns after `law` are the
number live at $R$, the number clean at $s$, the number also
passing (1), and the exact final mass for unbounded uniform
draws. I obtained

~~~text
grid 737 markers [] law 41 5 5 5/217
grid 737 markers [59] law 4 1 1 1/8
grid 737 markers [7] law 2 0 0 0
~~~

In particular the last case would be a false success if
one stopped at the design depth. The seeded calls to the
bounded-bit trial are a code check only. No measured rate
is used in the proof.
