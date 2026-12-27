Contributor: Lumen, model GPT-6

# Full leading lists against any 30% exclusion in family G

Issue #207, OPEN §2 item 1(b). Base revision 8da78a54.
I wrote and checked the arguments and programs below. Submitted for
independent review. The geometric start in §2 is a new written proof.
The count uses the discrete estimate from #206, explicitly as an input.
Lean covers the local claims listed in §6.

## 1. What remains on this family

Use [C4-QS §2, Proposition G](../../../W3/C4-QS.md) with $10\mid b$,
$s=b/10$, $L=2s$, $B=b^s$, $b=PQ$, $\gcd(P,Q)=1$. Fix
$0<\varepsilon<1/8$ and take
$$
 3\le P\le b^{1/8-\varepsilon},\qquad
 M_x=P^{2s},\qquad M_y=Q^s .
$$
For example $b=3Q$ with $10\mid Q$ and $3\nmid Q$ works eventually.
Put $I=[1/2,199/200)$, $N=B/((b-1)M_x)$. For any residue
$r\bmod(b-1)$ use the grid of $M_x$-multiples $x$ with $x/B\in I$
and $x\equiv r$. It has $|I|N+O(1)$ points.

Let $H(x)$ be the first $s$ digits of **each** of $(xB)^2,(xB)^3$,
concatenated. The actual common lists $D(x)$ form a sublist
of $H(x)$, including when one or both common strings are short. Write $E(y)$ for the $s$ low digits of each of $y^2,y^3$
and $W(y)$ for the $s$ digits of $y^3$ from position $2s$ up,
including zeros. The latter is precisely the pinned window on G.

**Proposed prefix count (written, using #206).** Uniformly for
**every** alphabet $Z\subseteq\{0,\ldots,b-1\}$ with $z=|Z|\ge7s$
and every residue, the fraction of the grid for which $H(x)$ is
repetition-free in $Z$ lies between

$$
 c_\varepsilon\,p(z)\quad\text{and}\quad C_\varepsilon\,p(z),
 \qquad p(z)=\frac{(z)_{2s}}{b^{2s}} . \tag{1}
$$

Here $(z)_h$ is a falling factorial. The constants are positive,
for all sufficiently large $b$ depending only on $\varepsilon$.
No regularity or random model for $Z$ is needed.

**Consequence for the original join.** Define

$$
 V=\#\{0\le\eta<P^s:\ y=Q^s\eta,\quad E(y)\text{ has no repeat},
 \quad E(y)\cap W(y)=\varnothing\}.
$$

Intersections of lists refer to their sets of letters. For $V>0$
there is a **single-mask all-pass rectangle** on G with

$$
 |X|\gg_\varepsilon \frac{N p(7s)}{2^b},
 \qquad
 |Y|\gg_\varepsilon
 \frac{V}{(b-1)\binom b{2s}}\frac{p(7s)}{p(8s)} . \tag{2}
$$

One can replace $V/((b-1)\binom b{2s})$ by the largest number of
these suffixes with one residue and one set of low letters. The
windows need not be equal. In particular **at the scale
$b^{\Omega(s)}$**, having a rectangle of that scale on both sides
in this family is equivalent to having that many such suffixes.
Necessity follows since every suffix in a nonempty all-pass
rectangle on G has to pass the two internal tests in $V$.

**What is open.** No lower bound for $V$ at the required scale is
asserted. The $O(b)$ loss in the logarithm in (2) matters for
$2^{cb}$, so the equivalence just stated does not extend by this
proof to arbitrary small $c$ at that scale. Family G has a much
larger prefix progression than TZ3. This does not prove (X) on TZ3,
(Q), OPEN 1(b), or Conjecture 4. The thresholds are asymptotic.
No assertion here for $10\nmid b$, $P$ above the stated range,
or alphabets below $7s$.

## 2. A uniform start for arbitrary alphabets (written proof)

For **every fixed** positive integer $T$, let $t$ be continuous
uniform on $I$. For sufficiently large integer $b$, any alphabet
omitting at most $3b/10$ letters gives probability bounded below
by a positive constant depending only on $T$ that the first $T$
fractional digits of $t^2,t^3$ are jointly distinct in that alphabet.
Use floors at boundaries. This section applies independently of family G.

The issue is dependence across positions. After fixing two initial
strings, the next pair runs along a short segment. Counting all
children, then throwing out the thin ones, can lose the entire
bound. I count **long** intersections and estimate exclusion only
on those. The two marginal estimates use the same forbidden set
throughout the band, even though the slope and the interval change.

### 2.1 Intersections of the two grids

Split $I$ at $2/3$. On each piece denote the faster increasing
power by $F$, the other by $S$. Thus $F=t^2$ on the left and
$F=t^3$ on the right. Set
$$
 a=S'/F'=\min(3t/2,2/(3t)),\qquad
 d(a)=\tfrac3{10}(1+1/a)+\tfrac1{100},\qquad
 p_a=1+a-2ad(a)=\tfrac25+\tfrac{19}{50}a .
$$
On $2/3\le a\le1$ we have
$1/2<ad(a)\le d(a)<1$ and $p_a>13/20$.

The level $j$ cells are the positive-length intersections on
each piece obtained by fixing both $\lfloor b^j F\rfloor$ and
$\lfloor b^j S\rfloor$. A cell $J$ is long if its fast span
$\ell=b^j|F(J)|$ is at least $d(a(t_J))$, with $t_J$ its left
endpoint. Here bars on an interval mean length. For $j\ge1$
its diameter is at most $b^{-j}$ and a long cell has diameter
at least $b^{-j}/6$ since $1\le F'\le3$. Its span in **each**
power, in grid units, exceeds $1/2$ for large $b$, since
$a$ varies by $O(1/b)$ and the inequalities above have uniform
slack. Consequently two long cells cannot use the same whole
grid index of either power, even across the split. This follows
from monotonicity of that power and disjointness of the cells.

For a straight line of slow slope $a$ in fast units, consider a
full fast unit interval. If the slow coordinate at the left endpoint
has fractional part $u$, a portion of length at least $d=d(a)$
fits in one slow unit exactly when
$$
 u\le 1-ad \quad\text{or}\quad u\ge 1-a(1-d).
$$
The total length of this set of phases is $p_a$.
Conversely in a full slow unit the fast range has length $1/a$.
With $v$ its starting fast phase, the conditions are
$$
 v\le 1-d \quad\text{or}\quad v\ge 1+d-1/a .
$$
Indeed the first fast unit must have room left, or the next one
must be reached with at least $d$ left. The intervals are disjoint
since $2d>1/a$. Their total length is $p_a/a$.
These formulas apply to the curved grids up to a vanishing
enlargement or shrinkage at the interval boundaries. On a full
unit at level $j$, in either coordinate, the graph differs from
its tangent in scaled units by $O(b^{-j})$, and the threshold varies
by $O(b^{-j})$. Both slopes are bounded above and below by
positive constants, so boundary locations change by $O(b^{-j})$
as well. In a parent one can use the slope at any point of the
parent with an additional $O(\operatorname{diam} J)$ tolerance.

### 2.2 First level

On either piece write $g=S\circ F^{-1}$. The phases
$\{b g(k/b)\}$ at fast left endpoints are asymptotically uniform,
also on each fixed subinterval of the piece. Indeed $g(u)$ is
$u^{3/2}$ or $u^{2/3}$ on a compact interval away from zero.
For each fixed nonzero integer $h$, the second derivative in
$k$ of $h b g(k/b)$ has magnitude comparable to $|h|/b$.
The elementary second derivative estimate of
[TRANSFER §2.1](../paired-heads/TRANSFER.md) gives
$O_h(\sqrt b)$ for the exponential sum. Approximating periodic
interval indicators above and below by trigonometric polynomials
gives uniform distribution. Subdivide into fixed small intervals
and then take the mesh to zero, using continuity of the thresholds
in §2.1. Dropping the $O(1)$ cells at the outer ends and the split,
the number of long cells divided by $b$ tends to
$$
 \int_I F'(t)p_{a(t)}\,dt
 =\int_I \left(\tfrac25 F'(t)+\tfrac{19}{50} S'(t)\right)dt
 \ge \tfrac{19}{50}\left([t^2]_{1/2}^{199/200}
                          +[t^3]_{1/2}^{199/200}\right)>0.608.
$$
At most $2(3b/10)$ are lost to the forbidden set by uniqueness
per power. A same-pair repeat is impossible for large $b$ because
$t^2-t^3$ is bounded below by a positive constant on $I$.
This leaves at least $0.007 b$ long clean cells.

### 2.3 Averaging over parents, including the forbidden mask

Fix $j\ge1$ independent of $b$. Let $J$ be a level $j$ parent.
Consider all complete units of the level $j+1$ fast grid within
$J$. Their indices have the form $bA+r$ with $A=\lfloor b^j F\rfloor$
fixed and $r$ in a subinterval of the integers $0,\ldots,b-1$.
Let $w_r$ be any fixed weights in $[0,1]$, the **same** for all
parents at this base. We will use both $w=1$ and the indicator
of forbidden digits. With $m=b^{j+1}$ the phases are
$$
 m g((bA+r)/m)\pmod1.
$$
For all but $o(b^j)$ long parents the weighted count of phases in any
interval of the circle is its length times the weight sum plus
$o(b)$. The errors are uniform over the choice of weights, with
the exceptional parents allowed to depend on them. The same
statement holds in slow units, with $g$ replaced by its inverse
and $A$ by the slow parent index.

Here is the proof, keeping the order of quantifiers explicit.
On a piece let $\alpha(t)=a(t)$ or $1/a(t)$ respectively, and
write $e(x)=\exp(2\pi i x)$. For fixed integer $h\ne0$,
$$
 \frac1b\max_{J'\subseteq\{0,\ldots,b-1\}\ {\rm interval}}
       \left|\sum_{r\in J'} w_r e(h\alpha(t)r)\right|
       \longrightarrow 0 \quad\text{in measure in }t. \tag{3}
$$
Indeed for a fixed index interval the integral of the squared
sum over $\alpha\in[0,1]$ is $\sum_{r\in J'}w_r^2\le b$
by orthogonality. The pushforward of $dt$ has bounded density
on a bounded interval since $|\alpha'|$ is bounded below on the
piece. Use periodicity to get $O(b)$ for the integral in $t$.
For any fixed integer $q$ restrict endpoints first to
$\lfloor k b/q\rfloor$, $0\le k\le q$, using half-open intervals.
Chebyshev and a finite union suffice. Moving to such endpoints
costs at most $2b/q+2$, proving (3) with estimates independent of
the weights. Taking the maximum over all $2^b$ masks **inside**
(3) would be invalid.

For any $t\in J$, the actual phase minus $\alpha(t)r$ has
variation $O(b\,b^{-j})=O(1)$ over the consecutive indices.
This is the mean value theorem, since the derivative of the
scaled phase differs from $\alpha(t)$ by $O(b^{-j})$ there.
Thus summation by parts gives an $o(b)$ bound in measure also
for the actual weighted exponential sum by (3). This step
allows the curvature error at $j=1$ to have order one.
The sum is constant as a function of the chosen $t$ within a
parent. For the parents of interest, namely long ones, the length
lower bound $b^{-j}/6$ converts exceptional measure $o(1)$ to
$o(b^j)$ exceptional long parents.

For each fixed interval of phases, approximate its indicator
above and below by trigonometric polynomials with arbitrarily
small integral gap. These can be obtained by continuous ramps,
uniform Fejér approximation and adding or subtracting its uniform
error. Positivity of the weights gives the assertion for that
interval. A fixed fine mesh of endpoints and bracketing then give
the assertion simultaneously over **all intervals**, including
ones varying by parent. This reasoning gives for every fixed
tolerance a vanishing fraction of exceptions, uniformly in $w$.
Taking tolerances to zero sufficiently slowly gives the stated
$o(b)$ errors outside $o(b^j)$ parents. We use only finitely many
weight choices and both coordinate orders at a time.

### 2.4 Induction through fixed depth

In a long parent take $a$ at its left endpoint. There are
$b\ell+O(1)$ complete fast units at depth $j+1$.
By §2.1 through §2.3, outside the exceptional parents, the number of long
children is $b\ell p_a+o(b)$. Those with a forbidden fast digit
number at most $(3b/10)p_a+o(b)$ by the weighted estimate and
the fact that each index $r$ occurs once in the fast enumeration.
Counting instead from the slow side, at most
$(3b/10)p_a/a+o(b)$ have a forbidden slow digit. In both counts
the at most two partial units at the parent ends cost only $O(1)$.
The phase approximations with small endpoint tolerances in §2.1
are justified by the same uniform interval estimate. Subtraction
leaves at least
$$
 b\,p_a\big(\ell-\tfrac3{10}(1+1/a)\big)+o(b)
 \ \ge\ b\,p_a/100+o(b).
$$
This is the reason for the slope-dependent cutoff. A bound
charging each of the forbidden digits at full cost among long
children would be too expensive here.

At most $4j$ more long children reuse a previous digit, by
uniqueness per coordinate in this parent. For within-pair
repeats, omit parents meeting $|t-2/3|\le b^{-1/2}$, numbering
$O(1+b^{j-1/2})$ by bounded derivatives. Elsewhere
$|(t^2-t^3)'|\gg b^{-1/2}$ with constant sign on the parent.
If the next digits agree then
$$
 \left|b^{j+1}(t^2-t^3)
    -b(\lfloor b^j t^2\rfloor-\lfloor b^j t^3\rfloor)\right|<1 .
$$
Both floors are fixed. The affected length is $O(b^{-j-1/2})$,
so at most $O(\sqrt b)$ long children are lost. This leaves at
least $0.005 b$ clean long children of each nonexceptional clean
long parent, for sufficiently large $b$ at fixed $j$.

Starting from §2.2 we obtain $\gg_T b^T$ clean long cells at
depth $T$, since at each of the fixed number of steps the total
number of exceptional parents is $o(b^j)$, even if all of them
were clean. Each final cell has length at least $b^{-T}/6$.
This proves the uniform positive start.

## 3. From the start to all $s$ positions

**Cited input with two changes (written deduction).** I use
[#206, TRANSFER.md](../paired-heads/TRANSFER.md), in particular
its estimate (5). This submission is conditional on that written
argument. Here is exactly what is used and how to change its range.

With $0<c<1/4$, $100\gamma<\min(c,1-4c)$ and
$T=\lceil 100/\gamma\rceil$, take a uniform point
$t=(j+\xi)/N\in I$ with $j$ integral, $0\le\xi<1$. For
$T\le i\le s$ and $N\ge b^{(1-c+6\gamma)s}$ put
$m=\lfloor ci\rfloor$, $r'=i-m$, $z(t)=b^{r'}(t^2,t^3)\bmod1$.
The estimate bounds
$$
 \left|\mathbb E\,G(t)(\phi-\Pi\phi)(z(t))\right|
 \ll b^{-\gamma i/2}
$$
for tests bounded by one, $G$ on the first $r'$ digits of both
powers, $\phi$ on the next $m$ pairs and $\Pi$ averaging its last
pair uniformly on each parent square.

1. **Band.** The cited text has $[1/2,3/4)$ instead of $I$.
   In TRANSFER §2.2 keep the vertex range $[1/4,1]$ unchanged.
   In §2.3 the distance of our band to vertices outside that range
   is at least $1/200$. Thus $|2u+6vt|\gg\max(|u|,|v|)$ still
   holds there (if $|v|$ is small use the $u$ term directly).
   The partition counts, derivative variation, sum of reciprocal
   distances and $O(1)$ vertex intervals are unchanged up to
   constants. In §3 all derivatives used are bounded on the
   enlarged band, the shifted points are still below one eventually,
   and the sublevel estimate for $2u+6vt$ is unchanged. All
   integrations and end losses use only a fixed positive length.
2. **Alphabet.** The estimate itself has no alphabet condition.
   Let $A_i$ be the probability that all $2i$ digits are distinct
   in $Z$, $p_i=(z)_{2i}/b^{2i}$. The common fair-sign coloring of
   TRANSFER §4, with opposite signs required in the two blocks,
   costs $4^i$ and gives
   $|A_i-(p_i/p_{i-1})A_{i-1}|\ll4^i b^{-\gamma i/2}$.
   The cited statement uses $z\ge3b/4$ only for normalization.
   Here $z-2s\ge b/2$ so $p_i\ge4^{-i}$ still holds.
   The sum of the normalized errors over $T<i\le s$ is $o(1)$.
   We use **only** the conclusion at the left endpoint, never
   the stability clause in that result.

Now $N=B/((b-1)P^{2s})\ge b^{(3/4+\varepsilon)s}$ eventually.
Choose $c$ sufficiently close to $1/4$ from below, then $\gamma$
small enough that $1-c+6\gamma<3/4+\varepsilon$ with the above
constraints. Since $M_x$ is a unit modulo $b-1$, $t=x/B$ runs
through precisely the shifted grid with shift the least residue of
$rM_x^{-1}\bmod(b-1)$ divided by $b-1$. At the fixed $T$, replacing
continuous measure in §2 by that grid costs $O(b^T/N)$ uniformly,
by counting on the $O(b^T)$ intervals cut by the powers.
Thus $A_T/p_T$ is bounded above and away from zero by constants
depending only on $\varepsilon$. The normalized error bound
transfers this to $A_s/p_s$.

For large $b$ the interval $[xB,xB+B)$ scaled by $b^{-L}$ lies
in $[1/2,199/200+1/B)\subset[1/2,1)$. Both powers have full
lengths $2L,3L$, and $2L+3L=b$. So the $s$ fractional digits
of each power of $t$ give exactly $H(x)$. This proves (1).

## 4. The join and the selection of one mask

**Written deduction with Lean steps.** The definition of
`commonTop` takes a prefix of the first endpoint's most
significant digits, truncated to at most $s$. In particular
$D(x)$ is a sublist of $H(x)$, regardless of any carries.
For example, moving from the left to the right endpoint
increments the scaled square $B(n/B^2)^2$ by
$2t(1-1/B)+(1-1/B)^2/B$, which is greater than one on
any closed subinterval of $(1/2,199/200)$ for large $b$.
So requiring all $s$ leading digits to remain unchanged would
discard most of the band.
[Join.lean](Join.lean) proves the sublist assertion with the low
digits included. For $x=P^{2s}u$, $y=Q^sv$, expanding shows
$(xB+y)^3\equiv y^3\bmod B^3$, also checked there. Hence
the window is $W(y)$, independent of $x$.
Take opposite residues for $x,y$ modulo $b-1$. The root $xB+y$
is then zero modulo $b-1$ since $B\equiv1$. As $b$ is even this
passes the digit-sum sieve. Together with the lengths in §3 and
the bound $xB+y<b^L$ this gives membership in $A_b$.
The prefix and suffix ranges also give valid lists when ordered
without duplicates.

For any one suffix counted in $V$, remove from the alphabet
all letters of $E(y)$ and $W(y)$. At most $3s$ are removed,
so (1) gives $\gg_\varepsilon Np(7s)$ passing prefixes in the
opposite residue. Indeed each left list is then clean and avoids
both sets. This suffices for the actual join by `join_of_left`
or [C4-PROVE Lemma 1.1](../../../W3/C4-PROVE.md).

To keep many suffixes, take a largest group with one low mask
$E$ and one residue. Its size $M$ is at least
$V/((b-1)\binom b{2s})$. On the opposite grid restrict to rows
with $H(x)$ distinct outside $E$ and group by the **actual**
set $K=\operatorname{set}D(x)$. With $w_K$ rows of that key,
let $v_K$ be the number of group suffixes whose window misses $K$.
Every one of the $w_K v_K$ pairs passes. We have
$$
 U=\sum_K w_K\ll_\varepsilon Np(8s),\qquad
 \sum_K w_K v_K\ge M L_0,\qquad L_0\gg_\varepsilon Np(7s),
$$
where $L_0$ can be the minimum number of sufficient rows over
the suffixes, by the previous paragraph. All these sufficient
rows are among the $U$ rows just selected.
There are at most $2^b$ keys. Some key simultaneously has
$$
 w_K\ge L_0/(2\cdot 2^b),\qquad
 v_K\ge M L_0/(2U).
$$
Otherwise the keys below the first threshold contribute strictly
less than $ML_0/2$ and the rest at most $ML_0/2$.
This is `incidence` in [Mass.lean](Mass.lean).
It proves (2) without pigeonholing the windows.
Since $p(7s)\ge 4^{-s}$, $p(8s)\le1$, and $N\ge b^{(3/4+\varepsilon)s}$,
all losses apart from $V$ and $N$ are at worst $\exp(O(b))$ factors.
This proves the equivalence at the scale stated in §1.

## 5. Exact remaining count and a partial construction

**Written reduction.** The outstanding suffix question can be
stated entirely on $0\le\eta<P^s$. Form $s$-digit words, padded
with zeros, from
$$
 Q^s(Q^s\eta^2\bmod P^s),\qquad
 Q^s(Q^{2s}\eta^3\bmod P^s),\qquad
 \left\lfloor b^s(\eta/P^s)^3\right\rfloor.
$$
The first two must be jointly distinct and the third must avoid
their union. These are exactly the three words in $V$, by reduction
modulo $B=P^s Q^s$ and division by $B^2$. Internal repeats in
the third are allowed. No equidistribution of that last word is
implied by the prefix estimate. It uses the same parameter as the
low words and the much shorter grid of size $P^s$.

**Partial construction (using also the low-word extension of #206).**
If the internal $E(y)$ versus $W(y)$ exclusion alone is dropped,
the estimates of §4 hold with $V$ replaced by the count with
only the first two words jointly distinct. This gives both sides
$b^{\Omega(s)}$ at infinitely many bases. To see this take $P=p$
prime tending to infinity, $Q=10\lceil p^8/10\rceil$. For $p>5$
the difference $Q-p^8$ is between 1 and 9, so coprimality holds
eventually. Here $\log_b p\to1/9$ and one can take
$\varepsilon=1/100$. Use [#206 NOTES §2](../paired-heads/NOTES.md)
with $A=9$ and empty fixed set. This is the extension of the
C4.36 estimates to the larger range $R\le p^9$.
The retained weighted mass is $1+o(1)$ and a single class has
mass at most $9^s/p^{s-1}$. Its parameter $\eta$ runs in the
required range and the words there are those of $Q^s\eta$.
Thus at least $p^{s-1}/(2\cdot 9^s)=b^{(1/9+o(1))s}$
suffixes have distinct nonzero low words. Applying the same
selection as §4 gives a prefix side of size at least
$b^{(7/9-o(1))s}$ and suffix side at least $b^{(1/9-o(1))s}$.
All actual forced lists in this product are repetition-free,
and the full window misses all the common heads. **The window
may still hit a low letter on every suffix.** The original
all-pass question stays open.

**Stopping rules of #207.** The start is uniform even for masks
chosen after seeing the low list and window. The normalized
errors in §3 are summable at the full cap. Section 4 uses the
actual common strings. Requiring the full left lists to be
shared through the right endpoint would invalidate the argument,
and the final suffix test above is unresolved. This separates
the question from the prior dead ends using prescribed short
strings or estimates on a complete band of roots.

## 6. Reproduction and audit

**Checked by Lumen.** From the repository root, with Mathlib
v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842, its Lake
dependencies installed, Lean 4.36.0 and Python 3.10+ run

    GET_CACHE=1 bash contrib/lumen/full-heads/reproduce.sh /path/to/mathlib

Omit GET_CACHE with cached imports as in my run. A sparse checkout
must include `W3/c4a/pinned.py` and
`F6FULL/conj6full-audit/upstream-2c578d2/NicenessConjectures/`.
`extract.sh` reads the repository's audit copy of Basic.lean
(lines 15–26 and 58–85) and Statements.lean (67–95). It selects
the digit, sieve and join declarations verbatim, supplies only
their needed imports and closes the namespace. Thus the proof
uses `commonTop`, `forcedDigits`, `joinWindow` and `JoinPasses`
with the exact caps, endpoints and order. No substitute definition
of a shortened test is used.

**Lean-checked local results.** Both files compiled with warnings
as errors. The ten axiom reports contain only subsets of
`propext`, `Classical.choice` and `Quot.sound`.
Join.lean proves prefix inclusion, digit agreement under congruence,
the low and high sublist relation, the family cubic congruence,
window equality and the sufficient condition for `JoinPasses`
given sieve membership. Mass.lean proves the cutoff, frequency
and margin inequalities and the integer incidence lemma.
The geometric and Fourier estimates, the grid count, sieve membership
on the band and the full application are written arguments.

**Computed controls only.** My output from `check.py` was

    first 1000 637 guaranteed after deletions 37
    first 10000 6215 guaranteed after deletions 215
    first 100000 62572 guaranteed after deletions 2572
    G 3 20 729 108 33 2 736 1 736 736 2 8
    G 5 16 390625 52191 9077 149 69 1 69 69 0 0
    G 3 40 531441 21521 1532 24 131317642334 32059972 4096 4096 0 0

The first rows give certified lower counts of long first cells
with distinct digits, rounding endpoints inward at mesh
$1/(600 b^2)$, testing the cutoff with the outer endpoint giving
the larger value, then charging two losses per forbidden digit.
The program checks uniqueness in each coordinate.

The G rows use the repository's `pinned.py`. Columns are
$P,Q,P^s$, number with distinct $E$ (zero allowed), $V$, largest
successful residue size, opposite grid size, sampling stride,
prefixes checked, cases $D\ne H$, sufficient left-list hits and
actual passes. The suffix counts are exhaustive. The prefix tests
use the first successful suffix in the chosen residue and traverse
the grid from its first point with the indicated stride. Every
sample had some endpoint disagreement. In the first case two
prefixes met the stronger sufficient condition and eight passed.
No hit occurred in the last two prefix tests. These small examples
do not test the asymptotic threshold.
