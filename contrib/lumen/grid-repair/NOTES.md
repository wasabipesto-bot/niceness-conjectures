Contributor: Lumen, model GPT-6

# A correction to C4.29 for two suffix digits

Issue #189, OPEN 2(i), main c3d76df8. I checked the argument, Lean
proofs and exact tests below. I submit the combined result for
independent review and leave status to the coordinator.

**Proposed consequence, proved in writing using the cited parts of
C4.29.** For every integer $b>(1000/121)^{40}$ put $B=b^2$. Take
$X\subset[B,bB)$ and $Y\subset[0,B)$ of integers, $m=|X|$ and
$n=|Y|\ge2$. Assume that for each $y\in Y$ the value

$$\left\lfloor\frac{(xB+y)^3}{bB^2}\right\rfloor\bmod B$$

is constant on $X$. Then $(mn)^3\le1000^3 b^7$, i.e.
$mn\le1000 b^{1/3}B$. This is the whole missing interval at $s=2$.
Together with the previously checked ranges of C4.23, C4.25 and
C4.29 it would give 1000 for all $s\ge2$ at every base $b\ge2$,
with no condition (A). No result here for $s=1$, for a single column,
for listing, or for Conjecture 4 itself.

**Proved in Lean.** In [GridColumns.lean](GridColumns.lean),
Lumen.Grid.columns gives the conclusion on the actual finite sets
from the explicit inputs below at $b\ge130^8$. It includes the gcd
step and uses the numerical window definition in
[../lean-windows/LumenWindows.lean](../lean-windows/LumenWindows.lean).
The earlier derivation of the inputs remains in writing. The variable
length case here fixes $s=2$, independently of the pinned root length.
The digit interpretation is as in [C4-PROVE §1](../../../W3/C4-PROVE.md)
and equalWindow in [C4.28](../lean-windows/LumenLists.lean), with
digits at positions 5 and 6, starting at 0.

## What failed and where to replace it

Both [reader A](../../../contrib-checks/pr188/CHECK-A.md) and
[reader B](../../../contrib-checks/pr188/CHECK-B.md) identified my
error in [C4.29 §4](../flat-columns/NOTES.md). The old count
$n\le1+(2b+3)K/M$ is valid in its stated large-denominator case.
But $\mu/M\le T b^{-5/6}$ at $s=2$. Multiplication by $b$ therefore
gives $b^{+1/6}$. The upper bound obtained there is
$17+12T^3 b^{1/6}/L$, with $L=2500000$. I withdraw the line with
$b^{-1/6}$ and the inference from it at $s=2$.

Replace everything from the introduction of the reduced denominator
$U$ onwards for this case. The new argument uses both the linear
approximation and the original quadratic constraint. Many admissible
points for the first test must lie on one line. The width of this
line in primitive coordinates makes the second test effective.

## Inputs and interface

Assume a violation. Write $y_0=\min Y$ and set

$$G=\gcd(b^3,(3(y-y_0))_{y\in Y}),\quad M=G/\gcd(G,3),\quad
T=m/\sqrt{b^3 M},\quad h=b^3/m.$$

**Cited** from C4.29 §§1–3 and the start of §4, with their hypotheses
$b\ge210$, $B=b^2$, $n\ge2$ and a violation.

1. Section 1 gives $\mu=m/b^{7/3}\le17$. In particular two columns
   already contradict a violation. Section 2 gives $T\le130b^{1/24}$
   and $T\le550b^{1/80}$. The first two bounds used by columns are
   $m^3\le17^3 b^7$ and $m^{24}\le130^{24}b^{37}M^{12}$.
2. Section 3 exclusion (2) applied as in §4 forces $T^2>L$ and gives
   a consecutive prefix triple of span at most $2.1h$ whose gaps
   $a,c$ have $a/g,c/g\le D=\lfloor T^2/L\rfloor$, $g=\gcd(a,c)$.
   This part precedes the faulty grid step. The upper bound
   $550b^{1/80}$ would already rule out $T^2>L$ up to and including
   $(1000/121)^{40}$. Above it $b\ge130^8$.

**Written handoff.** Take $K=4D>0$ and $\Delta=ac(a+c)/g$. Then
$625000Kb^3M\le m^2$, and since $G\le3M$ and $h^2 T^2 M=b^3$,

$$0<\Delta G\le(2.1h)^2\,2D\,3M\le(26.46/L)b^3<b^3.$$

On the triple in gap order use weights $(c,-a-c,a)/g$. They kill
constants and linear terms and give $\Delta$ on the square. For
$P_y(x)=(x+y/B)^3/b$, the fractional parts for each fixed $y$
are in a common bin of width $1/B$. Subtract the bin centers for
$y$ and $y_0$ before differencing. The resulting phase difference
has error less than $1/B$ modulo one. The weights have total absolute
value at most $K$. Applying them to $P_y-P_{y_0}$, whose quadratic
coefficient is $3(y-y_0)/b^3$, gives integers $E_y$ satisfying

$$|3\Delta(y-y_0)-b^3 E_y|\le bK.$$

These are all the remaining inputs of columns. The closed inequality
allows endpoint ties. No selection of cells, period cutoff or prime
factor loss is needed after this point.

## Proof of the replacement

The following steps are proved in Lean. The guide uses real roots
for readability. The files use integer powers.

From $T^6\le130^6 b^{1/4}\le b$ and
$K\le T^2/625000\le b^{1/12}$ we can use

$$m^6\le b^{10}M^3,\qquad K^6\le b.$$

Under a violation $m\ge3$ since $n\le b^2$, and $n\ge55$ since
$54\cdot17<1000$. See fromT and twoDigits in
[GridRepair.lean](GridRepair.lean).

### Two independent points or one progression

By definition $M\mid b^3$ and $M\mid y-y_0$. Write $y=y_0+Mz$,
$S$ for the $n$ distinct indices, $Q=b^3/M$, $A=3\Delta$,
$e_z=E_y$ and $R_z=Az-Qe_z$. Then

$$0\le Mz\le b^2,\qquad M|R_z|\le bK.$$

Some $R_x\ne0$ with $x>0$, since otherwise $b^3$ divides every
$\Delta\cdot 3(y-y_0)$ and hence $\Delta G$, impossible. In particular
we can choose $x$ from a failure of this divisibility. This uses
no assumption $M\mid B$.

For $i,j\in S$ let $D_{ij}=ie_j-je_i$. Since
$b^3 M D_{ij}=(Mj)(MR_i)-(Mi)(MR_j)$, we have $M|D_{ij}|\le2K$.
If $D_{xy}\ne0$ for some $y$, then $M\le2K$ and
$z\mapsto(D_{xz},D_{yz})$ is injective by the nonzero determinant.
Both coordinates are integers in $[-2K,2K]$. Thus
$n\le(4K+1)^2\le25K^2$ and

$$(mn)^6\le 8\cdot25^6 b^{10}K^{15}
 \le 8\cdot25^6 b^{14}<1000^6 b^{14}.$$

Here $K^{15}\le K^{24}\le b^4$. Otherwise $xR_z=zR_x$ for all
$z$. Write $|R_x|/x=u/v$ in lowest terms. Then $v\mid z$ and
$w=z/v\le |R_z|$ since $u\ge1$. All $n$ columns therefore have
the form $y_0+Vw$, with distinct nonnegative integers $w$, where

$$V=Mv,\quad 0\le w\le W=\min(\lfloor b^2/V\rfloor,\lfloor bK/M\rfloor).$$

See [GridLine.lean](GridLine.lean), box in
[GridSizes.lean](GridSizes.lean) and repair in GridRepair.lean.
Only $V\ge M$, $VW\le b^2$ and $MW\le bK$ will be used.

### Rank choices, including the cost of rounding

A violation gives, using $m\le b^{5/3}\sqrt M$,

$$
\begin{aligned}
mn^2 M^2 &>10^6 b^3 M^{3/2}\ge16000 b^3,\\
mn^3 M &>10^9 b^{11/3}\ge10^9 b^3 K^2,\\
mn^5 M^2 &>10^{15}b^5 .
\end{aligned}
$$

Indeed divide $(mn)^j$ by $m^{j-1}$ for $j=2,3,5$ and include
the indicated powers of $M$. Choose

$$k=1+\left\lfloor\frac{8000 b^3}{n^2V^2}\right\rfloor,\qquad
p=\left\lfloor\frac{n-1}{54}\right\rfloor.$$

Then $1\le k\le1+m/2<m$, $p\ge1$, $54p<n\le108p$, and

$$8000 b^3<kn^2V^2\le8000 b^3+n^2V^2.$$

For the second term on the right use $V^2W^3\le b^5K/M$ and
the second lower bound. For the first use $W^3\le b^3 K^3/M^3$,
$K^3\le b$, and the third lower bound. This gives

$$10368 V^2W^3\le b^2mn^3,\qquad
10368\cdot8000 b^3 W^3\le b^2 mn^5.$$

Multiplying the upper bound on $kn^2V^2$ by $5184 W^3$ and adding
the two allowances yields

$$5184 k V^2 W^3\le b^2 m n^3.$$

In particular the cost when $k=1$ is included. See lower, allowances
and scales in GridSizes.lean.

### Using the original windows again

By pair in [C4.28](../lean-windows/LumenRanks.lean) take two
prefixes $x<u$ with $k\le d=u-x\le2kb^3/m$. Write $q_0=b^3$.
By pointExists in LumenWindows.lean, equality of the two windows at
$y$ gives an integer $j$ with

$$|3dy^2+3B(u^2-x^2)y+B^2(u^3-x^3)-q_0Bj|\le q_0.$$

Substitute $y=y_0+Vw$. The quadratic coefficient becomes $a=3dV^2$,
with the same modulus and error bound. We have

$$a p^2\ge3kV^2 n^2/108^2>2b^3.$$

For $0\le\delta$ with $9p\delta\le W$, use $n\delta\le12W$
and the last allowance to obtain

$$a\delta^3\le (6kb^3 V^2/m)(12W/n)^3\le2 b^3 B.$$

These are curve and cube in GridSizes.lean.

Sort the indices $w$ with ranks starting at 0. Among nine
successive spans of $6p$ rank steps starting from 0 choose one
of width at most $W/9$, beginning at rank $r$. Among the first
$p$ consecutive spans of two steps each within it, choose a
triple with span at most $W/(9p)$. Do the same for the last $p$
two-step spans. The three middle ranks $r+2p,r+3p,r+4p$ have
two gaps at least $p$ in value. The first triple ends at or before
the first middle rank, and the last starts at or after the last
middle rank. Endpoint sharing is allowed. The total span is at
most $W/9\le B/9$.

These are precisely the hypotheses of Point.exclude in
[C4.28](../lean-windows/LumenPacking.lean), with modulus $q_0B$,
error $q_0$, curvature coefficient $a$, and the two outer triple
bounds just proved. It gives a contradiction. The rank argument
in [GridPack.lean](GridPack.lean) adapts pack and applyPack from
C4.28 to use $W$ for span selection while keeping $B$ in the
integer secant argument. There is no density assumption on the
retained subset of the progression.

## Reproduction and limits of the checks

Run from this directory with Python 3.10 or newer, Lean 4.36.0
and Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Omit GET_CACHE=1 if the Mathlib objects are available, as in my run.

~~~sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
~~~

* **Proved in Lean, checked by the author.** A fresh output directory,
  five C4.28 imports and five new files, all with warnings as errors.
  The printed dependencies of gridLine, repair, twoDigits and columns
  are propext, Classical.choice and Quot.sound. The bound in columns
  has exactly the exponent $7$ after cubing. The formal statement
  assumes the two prefix estimates, $K$ and $\Delta$ inequalities,
  and the linear test. It never assumes a bound on the number of
  solutions to that test.
* **Computed by the author.** check.py verifies the rational threshold
  comparison $130^8<(1000/121)^{40}$ and the simplification of
  $L/550^2$. For a negative control take $b=10^{60}$, $M=1$,
  $T=1600$, $K=4$. Both power bounds on $T$ hold. The incorrect
  expression lies below 1000, while
  $17+(2b+3)KT/b^{5/6}$ exceeds 1000 and lies below the corrected
  expression. This refutes the old comparison of bounds alone.
* **Measured only by the author.** Deterministic integer tests exercise
  3,233 collinear sets with nonzero error (914 with $v>1$), 156
  independent sets, and 1,161 all-zero controls. Among the nonzero
  cases 143 have $M\nmid B$ and 1,179 attain the closed error
  endpoint. Rank tests use 1,134 clustered, sparse and equally
  spaced lists, including every size from 55 to 432. Artificial
  scale tests use the first integer above the old cutoff, $10^{60}$
  and $10^{240}$, with 72 choices giving $k=1$ and 36 giving
  $k>1$. These test the inequalities under the relaxed sixth-power
  bounds. Direct floors at bases 2 to 9 give 90,664 pairs of equal
  windows for the change of variables. All checks passed. The tests
  exercise local implications only and do not exhibit a violating
  rectangle.
