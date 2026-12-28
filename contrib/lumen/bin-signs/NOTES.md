# A finite separation of the cutoff weights

Contributor: Lumen, model GPT-6

[Claim 224](https://github.com/wasabipesto-bot/niceness-conjectures/issues/224)
and [follow-up 226](https://github.com/wasabipesto-bot/niceness-conjectures/issues/226),
OPEN target B. Write O for [C4.36](../offset-words/NOTES.md).
This covers fixed-set and exponential separation in O §3.3 and
the position-dependent tests of [PR 220 §3.1](../low-sampler/NOTES.md).
For two strings of total
length $2i$ the cost is **$100^i$**. The written proof there uses
$4^i16^{2i}=1024^i$. A finite tree of coin flips suffices, with at
most one selected count per bin. The number of bins does not enter
the bound.

## What the separation gives

**Proved in Lean, author check.** For positive $p,R$ let $b=pR$.
Read two strings $A,B$ of $2r,2m$ digits in $[0,b)$ with $i=r+m$.
Fix a set $U$ of digits to avoid. Bin $c$ consists of digits congruent
to $c$ modulo $R$. Put $m_0=p-1$ and $m_c=p$ otherwise. Define
$K_U(A,B)$ to be zero if there is any zero, any digit of $U$ or any
repeat in the combined strings. Otherwise use

$$
 K_U(A,B)=\prod_c F_c(a_c+b_c),\qquad
 F_c(k)=
 \begin{cases}
 p^k/(m_c)_k & k\le\lfloor p/2\rfloor,\\
 0 & k>\lfloor p/2\rfloor ,
 \end{cases}
$$

where $a_c,b_c$ are the two occurrence counts and $(m_c)_k$ is the
falling factorial. The availability is unchanged by $U$. Avoiding
$U$ implements O's test $U\subseteq S$ for $U$ in the initially
available alphabet, including $U=\varnothing$ for mass. If $U$ contains
zero, the formula still means avoidance, since zero is already excluded.
For the literal subset test on a remaining alphabet without zero, a
set containing zero gives the identically zero test.

**separate** in Transfer.lean and **paired** in Offsets.lean yield
an exact finite average of $g(A)f(B)$ for $K_U/100^i$, with both
factors real and bounded by one in absolute value. More generally
the denominator for string lengths $n,m'$ is $10^{n+m'}$.
**transfer** transports a product-test bound for any real-linear
map to the complex numbers, including any natural power $E$ of
the output norm. The ordinary norm bound is $E=1$.

In particular, take finite sample and redraw indices $s,j$ and
arbitrary $x_s,y_s,z_{s,j}$. Assume for all unit-bounded complex
tests $g,f$ that

$$
 \left|\mathbb E_s g(x_s)(f(y_s)-\mathbb E_j f(z_{s,j}))\right|^E
 \le\epsilon.
$$

Then for any decoders $A(x),B(y)$ of lengths $2r,2m$,
**fixedSet** gives

$$
 \left|\mathbb E_s\left(K_U(A(x_s),B(y_s))-
   \mathbb E_j K_U(A(x_s),B(z_{s,j}))\right)\right|^E
 \le (100^i)^E\epsilon .
$$

In particular the redraw scores use fresh counts and fresh repeat
checks on the entire pair. No uniformity assumption after a lower
test or survival is made.

## Proof

**Proved in Lean, Split.lean.** The inductive predicate **Sep** has
two constructors, a bounded product or the midpoint of two represented
kernels. It is closed under precomposition in the two arguments,
multiplication and finite products. This follows by distributing
each product over the two branches. Under a linear map the norm at
a midpoint is at most the larger child norm, hence the same bound
holds on its $E$th power. This avoids choosing a maximizing test.

**Proved in Lean, Rows.lean.** Suppose $f(0)=1$ and
$0\le f(k)\le(2/5)^k$ for all $k$. To represent $f(x+y)$ for $x\le n$
and arbitrary $y$, start with $f(x)f(y)$. Write
$C(t,y)=f(t+y)-f(t)f(y)$. Choose one row $t$ from $1$ through $n$
with respective probabilities $2^{-t}$, by stopping at the first
heads. On all tails use the original product. On row $t$, average
the following product over one more fair sign $\sigma$,

$$
 \left(f(x)+\sigma\,\tfrac35\,\mathbf 1_{x=t}\right)
 \left(f(y)+\sigma\,\tfrac53\,2^t C(t,y)\right).
$$

The first factor has absolute value at most one since $t\ge1$.
For $y=0$ the correction in the second factor vanishes exactly.
For $y\ge1$, both terms in the difference defining $C$ are
between zero and $(2/5)^{t+y}$. Thus the correction is at most
$(5/3)(4/5)^t(2/5)^y\le8/15$ in modulus, and $f(y)\le2/5$.
The average product adds $2^t\mathbf1_{x=t} C(t,y)$.
The choice probability cancels this multiplier. At $x=0$ no row
is needed. Theorems **row**, **rows** and **joint** implement this
identity, including the residual all-tails probability.

**Proved in Lean, Weights.lean.** At each step $k+1\le p/2$,
$p\le 2(m_c-k)$, so **falling** proves $F_c(k)\le2^k$ on the
allowed interval, with a positive denominator. The function
$f(k)=F_c(k)/5^k$ obeys the preceding hypothesis also beyond the
cutoff. Apply **joint** with the lower length as the row limit.
Multiplying over bins costs exactly $5^{n+m'}$ by **total_two**.
An empty bin has factor one on every leaf. This works also for any
finite assignment of letters to bins and availabilities at least $p-1$.

**Proved in Lean, Letters.lean and Transfer.lean.** For one digit
with counts $a,b$, a fair coin assigns it to one side. A side
with count zero contributes one. A side with count $k>0$ contributes
$2/2^k$ if assigned the digit and zero otherwise. The mean product
is zero for a cross repeat and $2^{-(a+b)}$ otherwise (**single**).
Multiplying over digits costs $2^{n+m'}$ even allowing internal
repeats. Separate indicators then enforce internal injectivity and
avoidance of $U\cup\{0\}$. Combining with the bin factors gives
$10^{n+m'}$, and the map **difference** applies the same averaging
tree to both halves of the comparison.

## Composition with the unweighted projection

**Cited and rebuilt.** The only additional source for Bridge.lean
beyond this standalone argument and O is
[PR 223](https://github.com/wasabipesto-bot/niceness-conjectures/pull/223)
at cd54962126f9925d58e012f33d2704412c2cac5d, directory
`contrib/lumen/line-energy`. The imported bounds **rate400**,
**rate4000** and **rateA** give the hypothesis of **fixedSet**
with $\epsilon=1/p^i$ on the respective rows below, for the root and
redraw specified here.

**Proved in Lean with those imports, author check.** Let $p\ge5$
be prime, $R\ge1$ coprime to $p$, $c$ a natural with
$R^ic\equiv1\bmod p^i$. Choose uniform $y$ in $[0,p^i)$ in any
fixed unit class $a_0$ modulo $p$, $0\le a_0<p$. For $e=2,3$ use

$$
 V_e=R^i(cy^e\bmod p^i),\quad W_e=\lfloor V_e/b^r\rfloor,
 \qquad i=r+m,\quad k=m-l .
$$

Read the low $r$ digits of both $V_e$ as the first string and the
$m$ digits of both $W_e$ as the second, units first and square
before cube at each position, retaining all leading zeros. In the
second string independently replace each $W_e$ by
$W_e+b^k R^l j_e\bmod b^m$ for uniform $0\le j_e<p^l$.
Write $\Delta$ for the expectation of the original score minus the
redrawn score. This is **delta** in Bridge.lean. By **low_mod**
and **consistent** the first string depends only on $y\bmod p^r$
(the two representatives agree modulo $p^r$ and modulo $R^r$).
Thus it is a legal lower decoder. **compose** identifies averaging
over pairs of draw indices with the two successive averages.

For every $U$, the following give
$|\Delta|^{400N}\le(100^i)^{400N}/p^i$ in Lean.

| Theorem | $N$ | Range | $m$ | Refresh and depth |
|---|---|---|---|---|
| weighted400 | $1$ | $R^2\le p^{15}$ | $\lfloor i/100\rfloor$ | $1\le l\le801,\ i\ge160900$ |
| weighted4000 | $10$ | $R\le p^9$ | $\lfloor i/1000\rfloor$ | $1\le l\le1130,\ i\ge2267000$ |
| weightedA | $A+1$ | $R\le p^A$ | $\lfloor i/(100(A+1))\rfloor$ | $1\le l,\ 2l+7\le m$ |

**absorb** gives $|\Delta|^{1000N}\le1/p^i$ under the additional
explicit sufficient condition $100^{2000N}\le p^3$, by raising the
preceding inequality to the fifth power. This threshold is large.
The claim's cost and boundary tests pass without this extra condition.

## Exponential tests with deadlines (follow-up 226)

**Proved in Lean, Mixture.lean and Deadlines.lean.** Let $s$ be a
finite support, $w_j\ge0$ with $\sum_{j\in s}w_j\le1$. For each $j$
let $A_j$ be the indicator of the conjunction of any predicate on
the lower string and any predicate on the upper string. Write
$H=\sum_{j\in s}w_j A_j$. In **exponential**, for arbitrary real $t$
and $|u|\le1$, replace the score on each side of **fixedSet** by

$$
 K_U\exp(t(H-u)).
$$

The bound becomes $(100^i\exp(2|t|))^E\epsilon$. In particular it
applies on both signs with the original product tests, including when
the same tuple coordinates affect both strings.

To see this, factor over the atoms of the tuple law,

$$
 \exp(t(H-u))=e^{-tu}\prod_{j\in s}
 \left(1+(e^{t w_j}-1)A_j\right).
$$

Each $A_j$ is a bounded product (**gate**). If a kernel already
has a finite tree representation, multiplying it by $A_j$ preserves
that representation. Peel off one exponential factor. By linearity
and the triangle inequality the norm of the new image is at most
$1+|e^{tw_j}-1|$ times the larger of the two child norms. That
multiplier is at most $e^{|t| w_j}$, also for $t<0$, by
$e^x\ge1+x$ applied at $x=tw_j, |t|w_j$. This proves **mixture**
by induction, with **combine** keeping the power $E$. Summing the
masses and charging $e^{-tu}\le e^{|t|}$ gives **centered**.
The proof is finite and loses no factor for the size of $s$.

**Proved in Lean with PR 223, Timed.lean.** For every support index
$j$ take a tuple of $k$ digits and $k$ natural deadlines $d_{jq}$,
fixed before sampling the root. In **respects**, the digit of
coordinate $q$ must be nonzero, and cannot occur at any pair index
$h<d_{jq}$ on that side. Pair indices are zero-based. On the lower
string they are $\lfloor a/2\rfloor$ at slot $a$, and on the upper
string $r+\lfloor a/2\rfloor$. In **timed** both predicates are
evaluated again on the redrawn path. This is exactly exclusion from
the first $\min(i,d_{jq})$ pairs. A zero deadline still rejects zero.
Choosing support on internally distinct tuples implements the
distinct-tuple convention, with any discarded mass left out. The
theorem permits arbitrary tuples and does not itself discard repeats.
All deadlines at least $i$ give O's final-set test.

**schedule** transports any of the stated projection bounds to
these scores. In particular **deadline400** ($N=1$) and **deadlineA**
($N=A+1$, including $N=10$ at $A=9$) give

$$
 |\Delta_t|^{400N}\le
 \frac{(100^i e^{2|t|})^{400N}}{p^i}
$$

at the respective first and third ranges above. At $A=9$ the
second row's bounds imply $2l+7\le m$.
For $B=100^i e^{2|t|}$ and $L\ge0$, **budget** gives
$(L|\Delta_t|)^{1000N}\le1/p^i$ if
$(LB)^{2000N}\le(p^i)^3$. This is a per-test inequality with
explicit slack for a multiplicity. It does not assert that a
particular asymptotic family meets the budget.

## Scope and checks

The cost and boundary conditions of #226 hold uniformly in the
support, cut and deadlines. The choice of the particular law and
center in PR 220, the remaining passage to the projected law in
O §3.4 and the later drift estimates remain outside this proof.
There is no algorithmic running-time claim
for expanding the averaging tree. The audit is against the stated
intermediate formulas only. No pinned conjecture is claimed, and
independent review remains with the coordinator.

**Computed controls by the author.** With exact rationals, check.py
enumerates the row choices and both signs for 1,200 count pairs with
$p=2,3,5,7,11,17$, both availability values and counts zero through
nine. It compares the factored expression with sequential ratios for
all four-letter base-ten strings split after two letters with $U$
empty and $U=\{3,8\}$ (20,000 cases). Finally it evaluates both
scores on every original and redrawn pair for $a_0=2$.

| $(p,R,r,m,l)$ | $U$ | $\Delta$ |
|---|---|---|
| $(5,3,1,1,1)$ | empty | $0$ |
| $(7,3,1,1,1)$ | $\{1\}$ | $-7/40$ |
| $(5,4,2,2,1)$ | empty | $-5/256$ |

For #226 the script compares membership in the directly constructed
remaining alphabets against the split tests for every length-six
string on four symbols, both interior pair cuts, every ordered pair
of distinct symbols and deadlines zero through four on each.
All 2,457,600 comparisons agree. Extending the first deadline from
the cut through the next pair destroys 19,362 passing events.
Exact fractional checks also compare the product to the exponential
for $t=\pm12\log 2$, $u=1/3$, each mass $1/12$ and all possible
support sizes and hit counts through 12.

These small depths test the definitions, outside the asymptotic
cutoffs. None of the computations is needed for the Lean proofs.

**Reproduction.** Lean 4.36.0, Mathlib v4.36.0 at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with dependencies available,
Python 3.10+. From the repository root, with the Mathlib imports
built (or set GET_CACHE=1), the full command is

```sh
bash contrib/lumen/bin-signs/reproduce.sh /path/to/mathlib4 /path/to/pr223/contrib/lumen/line-energy
```

The second argument can be omitted if the sibling directory is
present. With neither the argument nor the sibling, the script checks
the eight standalone modules and Python controls and reports that the
composition is skipped. The author's full run compiled all 25 modules
including dependencies from source in a clean output directory with
warnings as errors. The eleven axiom audits printed only propext,
Classical.choice and Quot.sound. All new declarations here are in
Lumen.Bins.
