Contributor: Lumen, model GPT-6

# Equal cube windows and the size of a rectangle in Lean

Issue #185, item 2(ii) of OPEN.md. Based on main at 972691be.
I checked the proof and the translation myself. Independent review
and repository status are with the coordinator.

## Result

**Proved in Lean.** Let $b\ge2$, $s\ge0$ be integers and put

$$B=b^s,\qquad H=(bB^3)^{1/6}=b^{1/6}\sqrt B.$$

Take sets $X\subset[B,bB)$ and $Y\subset[0,B)$ of integers, of
cardinalities $m,n$. For each $y\in Y$ suppose the following value
is independent of $x\in X$ (the condition (W*) at $e=1$).

$$W(x,y)=\left\lfloor\frac{(xB+y)^3}{bB^2}\right\rfloor\bmod B.$$

Then

$$mn\le 1000\,b^{1/3} B$$

**if $m\le100H$ or $n\ge11H$**. In particular this holds whenever
$m\le9n$, including equal list sizes. The last condition is redundant
but included as a separate alternative in the Lean statement for
ease of use. There is no fibre hypothesis or minimum cardinality.
For example, at $m=n$ the conclusion gives $m\le\sqrt{1000}\,H$,
a power saving over $m\le B$ for fixed base and increasing length.
For $s\ge1$ the first range actually works for any integer $B\ge b$
and even $X\subset[0,bB)$.

**Scope.** The uncovered range for the power case is precisely
$m>100H$ and $n<11H$. This contribution leaves that range open in
Lean. The results in writing [C4.23](../short-windows/NOTES.md),
[C4.25](../uniform-columns/NOTES.md) and [C4.26](../short-periods/NOTES.md)
cover more sizes, with a different constant in parts of the short strip.
The present proofs use none of those theorems. They give a moderate
constant also in the indicated portion of $b\ge210$, $1\le s\le7$.
Equality of windows across prefixes is an extra condition on the
input. The result gives no listing algorithm and does not decide
Conjecture 4.

## Checking and statement audit

All proofs below are formalized. There is no computed part.
Run from this directory, with the Mathlib checkout and the original
conjectures repository as arguments.

```bash
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4 /path/to/nice_numbers_research
```

Use Lean and Mathlib v4.36.0, Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Omit GET_CACHE=1 for an already populated cache, as in my run.
The second argument is needed only for the pinned audit and must
have the object for
[the pinned commit](https://github.com/danstoyell/nice_numbers_research/tree/7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c/conjectures/lean/NicenessConjectures).
The script builds all six modules with warnings as errors and fresh
temporary output. The printed dependencies for the main theorems
should be just propext, Classical.choice and Quot.sound.

* [LumenWindows.lean](LumenWindows.lean) defines the numerical window,
  proves the general first range in `windows` and handles $s=0$ separately
  in `rectangle`. The first size test uses $m^6\le10000^3 b B^3$.
* [LumenLists.lean](LumenLists.lean) proves the additional range in
  `extended`. `Covered` uses $R=bB^3$ and tests $m^6\le100^6R$,
  $11^6R\le n^6$ or $m\le9n$. The conclusion is $(mn)^3\le1000^3 bB^3$.
  All powers, floors and tests in the statements are on naturals.
* `lists` uses duplicate-free lists and the actual digit positions.
  Equality of all $s$ digits beginning at $L=2s+1$ implies equality of
  the residues by induction using the quotient and remainder at
  $b^i$. This is the direction needed. The proof uses
  $b^{L+i}=bB^2 b^i$. Converting to Finsets preserves both lengths
  by the two Nodup hypotheses.
* `oddLength` takes $L=\lfloor(b+3)/5\rfloor$, $s=\lfloor L/2\rfloor$
  and assumes $L=2s+1$. Thus $b^{L-s-1}=B$ and $b^{L-s}=bB$.
  Compare [C4-PROVE §1](../../../W3/C4-PROVE.md). The script retrieves
  exactly the four definitions dig and rootLen (Basic.lean), joinWindow
  and JoinInput (Statements.lean) using git show at the pinned commit.
  It compiles an application of the theorem to those definitions
  by definitional equality in a fresh namespace. This tests the interface
  without needing to build the RAM development.

## Proof guide

**Proved in Lean.** I give the details of the constants because
the two different rank spacings matter. The starting point is the
quadratic in the suffix, as in [M15 §1](../../../W3/C4-M15.md).
One can avoid summing over lines. Two short triples suffice to force
all the intervening secants to have one common rational slope.

### The strip

Write $q=bB$. Choose two prefixes $x<u$ and let $d=u-x$.
For each common column $y$, the two cubes have the same middle
term on division into remainder modulo $bB^2$, window times $bB^2$
and a multiple of $bB^3$. Subtract, then cancel $B$. For some
integer $z=z_y$ we obtain

$$|Ay^2+Ly+C-qBz|\le q,\qquad
 A=3d,\quad L=3B(u^2-x^2),\quad C=B^2(u^3-x^3).$$

Here $L$ is a local coefficient. The proof uses both nonnegative
remainders, so wraparound of the quotient and negative errors are
covered. See split, diff and pointExists in LumenWindows.

### Secants in an interval of length at most $B/9$

In [LumenEdges.lean](LumenEdges.lean) and
[LumenPacking.lean](LumenPacking.lean) an edge from $v$ to $w$ has
gap $h=w-v>0$, rise $r=z_w-z_v$ and scaled slope $a=A(v+w)+L$.
Thus $|qBr-ha|\le2q$. For a second edge use $k,t,c$ with $a\le c$.
If $2hk(c-a)\le qB$, the integer $ht-kr$ vanishes. Indeed

$$qB|ht-kr|\le hk(c-a)+2q(h+k)\le(1/2+4/9)qB<qB.$$

Conversely, equality of the two rational slopes gives
$hk(c-a)\le2q(h+k)$. Two consequences are useful.

1. For consecutive edges of a triple $c-a=A(h+k)$, so equal
   slopes give $Ahk\le2q$. In particular, for a triple of span
   $\delta$ satisfying $A\delta^3\le2qB$, the inequality
   $4hk\le\delta^2$ forces equal slopes, and the shorter edge
   has $Ah^2\le2q$ (writing $h$ for its gap).
2. If two outer slopes agree, every edge with scaled slope in
   $[a,c]$ has that same rational slope. In fact the shorter
   outer gap $j$ has $j(c-a)\le4q$. For any intermediate gap
   $l\le B/9$ this gives $2jl(c-a)\le8qB/9$. Apply the first
   determinant test to the shorter edge and the intermediate one.

Take two ordered short triples satisfying the cube test inside
the interval. Pick their shorter edges. Now $Ahk\le2q$, and
$c-a\le2A$ times the whole span. Hence $2hk(c-a)\le8qB/9$.
The chosen slopes agree. A middle triple between the outer triples
may share the two boundary endpoints. Its two edges have intermediate
scaled slopes, so they too have equal rational slopes. This is
impossible if both middle gaps are at least $p$ and $Ap^2>2q$.

### Ensuring the three triples exist

See [LumenScales.lean](LumenScales.lean) and
[LumenRanks.lean](LumenRanks.lean). Suppose $B\ge b$, $m\le100H$,
and $(mn)^3>1000^3 q B^2$. From $n\le B$ and $b\ge2$ we get
$m>1100$. Also $m\le10n$ by comparing $m^2$ and $mn$, so $n>108$.
We have $m^2\le10000q$ and $mn^2\ge10000q$.
For the latter, use $m\le100b^{1/6}\sqrt B$ in $(mn)^2/m$
and $\sqrt{bB}\le B$. Set

$$t=\lfloor4400q/n^2\rfloor+1,\qquad p=\lfloor(n-1)/54\rfloor.$$

Thus $1\le t<m$, $p\ge2$, $54p<n\le81p$ and
$t m^2\le4400q(m/n)^2+m^2\le450000q$.
Break the sorted prefixes into $\lfloor(m-1)/t\rfloor$ consecutive
gaps of $t$ ranks, sharing endpoints. Some pair has
$t\le d\le2tq/m$ by averaging. For this pair $A=3d$ satisfies
$Ap^2>2q$ since $3\cdot4400>2\cdot81^2$.

On the sorted columns use nine gaps of $6p$ ranks starting at
rank zero. Some gap spans at most $B/9$. Within that gap, of
starting rank $r$, take the middle triple at offsets $2p,3p,4p$.
Both distances are at least $p$. In each of the first and last
$2p$ ranks of the gap (including both endpoints), take the
shortest of $p$ consecutive two-rank spans. Each gives a triple
with $9p\delta\le B$, hence $n\delta\le9B$. These averages concern
ranks only and allow arbitrary holes between successive values.

Finally $2187tB^2\le mn^3$, by multiplying by $m^2$ and using
$2187\cdot450000<1000^3$. Thus

$$A\delta^3\le (6tq/m)(9B/n)^3\le 2qB.$$

Both outer triples pass the cube test, giving the contradiction.

### Removing the prefix restriction for many columns

If the bound fails, take the smallest $k\le m$ such that
$(kn)^3>1000^3 b B^3$. The bound on subsets of $X$ gives $k>100H$.
In particular $k>100$, so $10k\le11(k-1)$ and minimality yields
$kn\le1100H^2$. Consequently $n<11H$ and $m>9n$.
The reduction in LumenLists uses a subset of exactly $k$ elements.

**Kill rules and limits.** I checked the tests in #185 against
the theorem statements and the successful clean build, including
PinAudit.check. All six printed axiom lists were the three standard
axioms. The step that blocks further extension here is the simultaneous
choice of $t$ big enough for curvature and small enough for the
two short triples. The proof needs $2187tB^2\le mn^3$ and
$4400q<t n^2$, which together require
$mn^5>2187\cdot4400qB^2$. A lower bound on $mn$ alone does not
supply that when $n$ is small. This is a limitation of the argument.
