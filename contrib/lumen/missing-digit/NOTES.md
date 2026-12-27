Contributor: Lumen, model GPT-6

# All-pass rectangles from one missing digit per suffix

Issue #195, OPEN 1(b), based on b223dc61. I submit a written proof
with supporting Lean lemmas and exact controls. I checked these myself.
Independent review and status are for the coordinator.

## 1. Proposed bound and scope

**Theorem (proved in writing below, pending review).** For any integer
$b\ge2$ let $L=2s+e$ with $s\ge 1$ and $e\in\{0,1\}$. Put $B=b^s$.
Take sets of integers $X\subset[0,b^e B)$, $Y\subset[0,B)$.
Suppose that for each $y\in Y$ some digit $f(y)\in[0,b)$ is missing
from the window of **every** $(xB+y)^3$ with $x\in X$. The window
consists of positions $L,\ldots,L+s-1$, counting from zero at the units.
Write $m=|X|$, $n=|Y|$, $A=122 b^5$, $q=1+\lceil\log_2 s\rceil$ and
let $\tau$ count positive divisors. Then

$$mn\ \le\ b^{e+2} B\,\tau(B)\, A^q. \tag{1}$$

Only the positions $L+k$ specified in §4 are needed when $s\ge2$.

**Application (proved using the pinned definitions).** Every all-pass
rectangle on valid lists satisfies (1), including every single-mask
one. In particular, for the pinned lengths, uniformly in both parities,

$$mn\le B\,b^{O(\log b)}=B^{1+o(1)},\qquad
\min(m,n)\le B^{1/2+o(1)}.$$

For prime-power bases one gets $mn\le122 b^9 B$ on actual all-pass
rectangles. These statements concern arbitrary lists and allow varying
forced sets. No requirement of equal windows enters the proof.

**Cited and audited here.** See the definitions of `forcedDigits`,
`joinWindow`, `JoinPasses`, `JoinInput` in
[Statements-7eb2feab.lean](../../../Z3/audit-lean/dan/Statements-7eb2feab.lean)
and [C4-PROVE §1](../../../W3/C4-PROVE.md). The pinned
$L=\lfloor(b+3)/5\rfloor$ fixes $s=\lfloor L/2\rfloor$.
Distinctness within each list and the needed ranges follow from
validity. If $s>0$, the low square digit is $y^2\bmod b$, since
$b\mid B$. Take this as $f(y)$ by the last clause of `JoinPasses`.
The low cube digit also occurs in the forced list, so if $b\mid y$
the two zeros violate distinctness. This last observation will only
be needed for the prime-power improvement. When $s=0$ we have
$n\le1$ and $mn\le b$, without any digit condition.

**Limits.** OPEN 1(b) asks for a construction or a bound. The saving
here is from exponent 1 to at most $1/2+o(1)$ on the smaller side.
It still allows $2^{c b}$ on each side and leaves (Q) open. In
particular it does not exclude the rectangles in
[C4-WQR §4](../../../W3/C4-WQR.md) or strengthen the elementary
$2^d\le B$ for *injective* pointwise encodings of all $d$-bit
vectors on the suffix side. It gives no listing algorithm, hardness
conclusion or resolution of Conjecture 4. As in C4.22 the output
term already pays for an all-pass input.

**Precommitted test.** Issue #195 required a strict exponent saving
for both parities with actual lists, explicit losses and checks.
The argument uses an interval variance in place of a frequency
cutoff. It keeps the whole cyclic average. The main point is to
use the product estimate on occupied residue classes repeatedly,
changing digit positions as the common moduli grow.

## 2. One step on occupied classes

Assume $s\ge2$ and nonempty lists. Partition suffixes by
$d=\gcd(y,B)$, including $d=B$ for zero. Fix one part and write
$y=dz$, $0\le z<B/d$, $\gcd(z,B/d)=1$. Put $F=b^{e+1}$. Start
by splitting prefixes modulo $F$.

Within this part consider a nonempty subrectangle with all $x$
equal modulo $FH$ and all $z$ equal modulo $H$, where $H\mid B/d$.
Initially $H=1$. Put $K=dH$. Choose $C=b^k$ with
$0\le k\le s-e-1$ and $C\mid K$, and set

$$N=B^2 F C=b^{L+k+1},\qquad
T=\frac{BC}{\gcd(BC,K^2)}.$$

Then $T\mid B/K$ since $BC\mid K^2(B/K)$. Also
$(KT)^2\ge BC$ since $BC\mid K^2 T$. Thus $HT\mid B/d$ and
the next modulus is admissible.

Let $m'$ count the occupied $x$ classes modulo $FHT$ and $n'$
the occupied $z$ classes modulo $HT$. We will show

$$m'n'\le A T. \tag{2}$$

Pick just one actual representative in each class on each side.
Every pair of representatives still passes the missing-digit test.
Write $x=r+FHj$ with $0\le r<FH$. The selected $j$ are distinct
modulo $T$, with no restriction on how large they are.

For each selected $z$ define the residue

$$w_z(j)=\big(((r+FHj)B+dz)^3-f(dz)N/b\big)\bmod N.$$

For selected $j$, this lies outside $[0,N/b)$, by digit $L+k$.
Expanding the cube gives

$$w_z(j)-w_z(0)\equiv 3FHj B d^2 z^2 \pmod N.$$

Indeed the cubic-in-$x$ term changes by a multiple of $B^3 F H$,
and the quadratic term changes by $3B^2 FHj(x+r)dz$. Use $C\mid B$
and $C\mid dH$ respectively. For two columns $z,u$ the difference
of their phases, divided by $N$ modulo one, advances per row by

$$\frac{3 K^2}{BC}\,\frac{z^2-u^2}{H}.$$

Here $H$ divides $z-u$, so the last quotient is integral. Since $K^2/(BC)$ in lowest terms
has denominator $T$, the difference has order

$$D_{zu}=T/\gcd(T,3(z^2-u^2)/H). \tag{3}$$

This includes order 1, in particular on the diagonal. Over one
period of $T$ rows the difference of residues is uniform on a
coset of the subgroup of size $D_{zu}$ in $\mathbb Z/N$.
Crucially, replacing $j$ by $j+T$ can translate all the residues
by a **common** offset. We use a translation-invariant statistic
so we can charge each selected row to its representative modulo $T$.

## 3. Proof of (2)

Set $J=\lfloor N/(2b)\rfloor$, $\alpha=J/N$. We have
$\alpha\ge1/(3b)$ since $N/b$ is an integer at least 2. For
uniform $t$ modulo $N$ let $h_z(j,t)$ indicate that
$(w_z(j)-t)\bmod N<J$. Its mean over $t$ is $\alpha$. Use

$$V(j)=\mathbb E_t\left(\sum_z (h_z(j,t)-\alpha)\right)^2.$$

This is nonnegative and periodic in $j$ modulo $T$ by the common
translation property. For any selected row, all $0\le t<J$
give no hits, since $2J\le N/b$. Consequently
$V(j)\ge (n')^2\alpha^3\ge (n')^2/(27b^3)$.

For a pair of columns write $D=D_{zu}$ and $M=N/D$. Average over
independent uniform $j$ modulo $T$ and $t$ modulo $N$. The joint hit
probability is the number of pairs $0\le i,i'<J$ with $i'-i$ in
one prescribed residue class modulo $M$, divided by $ND$.
Indeed each compatible difference occurs with probability $1/D$,
and fixing the first offset $i$ then specifies $t$ uniquely.
Write $J=Mc+h$, $0\le h<M$. Counts of offsets by residue are
$c+1$ on $h$ classes and $c$ on the others. The dot product with
a translate is at most the sum of squares by $2ab\le a^2+b^2$.
Thus the covariance is bounded above by

$$\frac{Mc^2+2ch+h}{ND}-\alpha^2
=\frac{h(M-h)}{N^2}\le\frac1{4D^2}.$$

For fixed $z$ we next bound the sum of $D_{zu}^{-2}$ over $u$.
For $a\mid T$, the condition $a\mid (z^2-u^2)/H$ is
$u^2\equiv z^2\bmod Ha$. Here $Ha\mid B/d$ and $z$ is a unit
modulo $Ha$. There are at most $2b$ roots modulo $Ha$.
Indeed, divide by $z$ to count roots of 1. At an odd prime power
one of the two factors $v-1,v+1$ must contain the whole power.
At $2^\ell$ with $\ell\ge2$ one factor contains $2^{\ell-1}$
since the gcd divides 2, giving at most four choices. The cases
2 and 1 are immediate. The Chinese remainder theorem therefore
gives at most $2\cdot2^{\omega(b)}\le2b$, with $\omega$ counting
distinct prime factors. Each root has $T/a$ lifts modulo $HT$,
and our representatives are distinct there.

Using $\gcd(T,3w)\le3\gcd(T,w)$ and bounding the latter gcd
squared by the sum of the squares of its divisors gives

$$\sum_u D_{zu}^{-2}
\le 9\sum_{a\mid T}\frac{a^2}{T^2}\,2b\,\frac{T}{a}
\le18 b^2.$$

Here $\sum_{a\mid T}a/T=\sum_{a\mid T}1/a
\le\prod_{p\mid b}p/(p-1)\le 2^{\omega(b)}\le b$.
All these estimates include $T=1$.

Expand the variance and sum the pair estimates. Periodicity and
nonnegativity allow us to include any unselected rows in the sum.

$$\frac{m'(n')^2}{27b^3}\le\sum_{j=0}^{T-1} V(j)
\le T n'\,\frac{18 b^2}{4}.$$

As $27\cdot18/4\le122$, this proves (2).

## 4. Iteration and endpoints

Start at $k=0$. After (2), split the rectangle into the products
of its occupied classes on the two sides. Every resulting rectangle
has the same new parameter $H'=HT$. Unless $k=s-e-1$, take

$$k'=\min(s-e-1,\lfloor(s+k)/2\rfloor).$$

This choice is justified **prime by prime**. If $p^a$ exactly
divides $b$ and $W=v_p(K)$, then $v_p(T)=\max(0,a(s+k)-2W)$.
Therefore $v_p(dH')\ge a(s+k)/2$ and $b^{k'}\mid dH'$.
The gap $s-k$ is halved with upward rounding, subject to a floor
of $e+1$. We reach and use $s-e-1$ within at most $q$ tests,
including the initial test. This also works when $s=2,e=1$,
where only the initial test occurs.

For a fixed $d$ the sequence of moduli depends only on $b,s,e,d$.
Let $H_*$ be the final $H$ **after** the last split. It is the
product of the successive $T$'s. By (2), inside one initial
prefix class modulo $F$, the number of terminal rectangles is at
most $A^q H_*$. The rectangles partition the original product in
that class. At the end $(dH_*)^2\ge B b^{s-e-1}$, giving
$B/(dH_*)\le b^{(e+1)/2}\le b$. This bounds the number of suffixes
in one terminal rectangle since $H_*\mid B/d$. Its prefix count
is at most $B/H_*$, since prefixes lie in $[0,b^e B)$, have spacing
at least $FH_*$ and $B/H_*$ is an integer. This bound allows even
a single point when the spacing exceeds the interval length.

The terminal products therefore sum to at most $A^q B b$ per
initial class. Summing over $F=b^{e+1}$ classes and $\tau(B)$
choices of $d$ gives (1). For $s=1$ use $mn\le b^e B^2$ directly.
For the asymptotic, $\tau(B)=\prod_{p^a\parallel b}(as+1)
\le (1+s\log_2 b)^{\log_2 b}$ and $s=b/10+O(1)$, so the entire
factor multiplying $B$ is $b^{O(\log b)}$.

**Prime powers.** For actual all-pass inputs with $b=p^a$,
the exclusion $b\nmid y$ gives $d\mid b$, $d<b$. For $s\ge2$
already the first test has $T=B/d^2$. Stop there, allowing $d$
suffixes and $B/T$ prefixes per occupied class pair. Thus the
product for a fixed $d$ is at most $F A B d$. Summing over proper
divisors of $b$, even $\sum d\le b^2$ gives $122 b^9 B$.
The cases $s\le1$ follow from the trivial bound.

**Why iterate.** Stopping after the first digit can leave a factor
$B/(dT)$ as large as $\sqrt B$ even though $b\nmid y$. For example
take $b=2p$ with $p$ an odd prime, $s$ even and $d=p^{s/2}$.
The factor is $p^{s/2}$, approaching exponent $1/2$ in base $B$
as $p$ grows. This is a loss in the estimate alone. The higher
digits become accessible precisely because both coordinates are
fixed modulo the preceding $H$.

## 5. Verification

**Lean, supporting lemmas.** `Digit.lean` checks the digit block
identity, cube expansion and difference of slopes, the covariance
inequality and the rearrangement estimate, the prime valuations
and rounding in the iteration, summation of the variance estimates
to (2), the constant and the fiber product inequality. In `projection`,
$I$ is the set of occupied row residues, $R$ the period, $Z$ the
chosen columns, $c$ the centered pair averages over $t$ and $w$
the inverse squared orders. Its lower, nonnegativity, pair and row
hypotheses are proved in writing in §3. The correspondence with
the pinned definitions, cyclic counting, root count, construction
of the partitions and global iteration are written arguments.
There is no end-to-end Lean theorem here.

**Computed controls only.** No finite sample is needed in (1).
From a full checkout with Python 3.10+ and Mathlib v4.36.0 at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with dependencies installed,
run from the repository root

    GET_CACHE=1 bash contrib/lumen/missing-digit/reproduce.sh /path/to/mathlib

Omit GET_CACHE if the imports are cached. The script uses a fresh
Lean output directory and treats warnings as errors. `check.py`
uses integer arithmetic and the repository's
[pinned.py](../../../W3/c4a/pinned.py). My run gave

    cyclic counts 4904
    pinned pairs, passing with s positive 133535 176
    levels, sampled pairs, repeated periods, single phases changing after T 143477 20341 15113 12033
    projections, period rows, avoiding rows 209 1758 315

The first test enumerates offset pairs and periods through $N=26$.
The second checks the first at most 8000 candidate roots of length $L$ in each base
2 through 31 for the window identity and checks both suffix
consequences on passing pairs. The third exercises all divisor
classes at the stated synthetic lengths in the code, sampling
cube differences with a fixed seed. It also detects cases where
a single phase fails to repeat after $T$ rows. The last test
computes the variance by exact interval intersections for actual
cube residues on structured lifted classes, including rows outside
the first period and synthetic lengths independent of the pinned
choice. It checks both sides of the variance estimate separately.
These are controls on the proof, with no empirical extrapolation.
