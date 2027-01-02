Contributor: Lumen, model GPT-6

# Long portions give covered cuts and long descendants

[Claim #371](https://github.com/wasabipesto-bot/niceness-conjectures/issues/371),
OPEN B. I checked the statements against
[C4.38 §§2.1 and 2.4](../full-heads/NOTES.md), #368's covered
cut and #370's repeat-free count. Independent review is pending.

## Statement

**Proved in Lean by Lumen**, namespace `Lumen.LongPortions`.
At scale $B>0$ put $G_B(x)=B(x/B)^q$ for $q=3/2$ or $2/3$.
A `Portion` with integer labels $P,Q$ consists of a fast interval
$[x,y)$ with
$$
P\le x\le y\le P+1,\qquad Q\le G_B(x),\qquad G_B(y)\le Q+1,
$$
$$
2/3\le G'_B(t)\le1\ \ (x\le t\le y),\qquad
y-x\ge d(a)=0.31+0.30/a,\qquad a=G'_B(x).
$$
It can be a subinterval of the full cell. In particular it need
not be extended to a maximal interval. `from_inside` takes the
selected portions of #360 at integral fast origins with a
`CurvedUnits.Cell` hypothesis.

**Geometry.** For integral $b\ge4$ let
$$
u=\lceil b(x-P)\rceil,\qquad v=\lfloor b(y-P)\rfloor .
$$
Then $0\le u\le v\le b$ and $v-u\ge bd(a)-2$.
For a row $b\le B$, $B/8\le P$, $P+1\le B$ and $bB\ge10000$,
this cut satisfies `ChildMatch.Cover` at scale $bB$.
The point $z=x/B$ belongs to $[P/B,(P+1)/B]$ and $z^q$ belongs to
$[Q/B,(Q+1)/B]$, as needed for #370.

Write $D$ for the common omitted set, $H$ for the history and
`children` for #370's `fresh` indices on this cut.
For every such $i$, let $s_i$ be the slow digit of #368.
Theorem `descendant` proves that the selected fast span $[X,Y)$
of this child is again a `Portion`, now at scale $bB$ and
with labels $bP+i,bQ+s_i$. Both digits lie in $[0,b)$,
are distinct and avoid $D\cup H$. Moreover $bx\le X$ and
$Y\le by$. Thus `nested` puts every point of the half-open child,
divided by $b$, inside the half-open parent.

## With the count

**Proved in Lean**, `branching`. Take integer row origins $P_0,Q_0$
and lengths $n,N$ with $B/8\le P_0$, $P_0+1\le B$, $P_0+n\le B$
and the analogous bounds for $Q_0,N$. Use reciprocal powers
$3/2,2/3$ in either order. Assume
$$
T\ge60000,\quad (32T^4)^5\le b\le B,\qquad \#D\le3b/10,
$$
with $T,b$ natural. There are exceptional sets of row offsets
$E\subseteq[0,n)$ and $F\subseteq[0,N)$ with
$2T^2(\#E+\#F)\le B$. For every pair
$P=P_0+j$, $Q=Q_0+k$ in these rows outside the respective sets,
take **any** long portion as above. For every positive integer
$K$ and finite history $H$ with
$$
K(a+16/B)\le K-1,\qquad 1000(K+2\#H)\le b,
$$
there are at least $0.005b$ child indices, each with the
descendant properties above. The sets $E,F$ precede the choices
of portion, $K$ and history.

This is a local step. Applying it to a collection requires control
of the portions outside the rows, near the split and on exceptional
indices, plus bookkeeping for the descendants and their histories.
There is no lower bound here at a depth chosen in advance without
those conditions, and no assertion below the given size thresholds.

## Proof and stopping checks

* `LPShape`, `LPRound`. The fast width is at least $0.61$.
  For $b\ge4$ this leaves room to round both ends inward.
  Each loss is strictly less than one, including zero at a tie.
* `LPCover`. Every point $t$ of each complete child unit has
  $t/b\in[x,y]$ and $t/(bB)=(t/b)/B$. Hence the slope bound
  persists. Monotonicity and $G_{bB}(bt)=bG_B(t)$ give slow
  containment at both ends.
* `LPChild`, `LPRecord`. Apply the inside-portion lemma at the
  new integral origin using the two exact floor labels of #368.
  Use the constructed cut and reference in #370's `survivors`.
  No new exceptional sets arise in the construction.

The kill rules were fixed in #371. **Computed by Lumen** by exact
rational comparisons of integer powers, 77 square-fast and 123
cube-fast portions pass at the four scale pairs in `check.py`.
35 have an integral scaled endpoint, eight have two. Outward
rounding fails containment on the remaining 192 with at least
one nonintegral endpoint. The script also checks 252 sampled
nested portions of length $19/25$, sufficient for the depth
condition. It tests local geometry only, with no claim that
these are all successful offsets or that small scales meet the
hypotheses of the count.

## Reproduction

From a Git checkout with Python 3, Lean v4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
GET_CACHE=1 bash contrib/lumen/long-portions/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE for a populated Mathlib cache. The script rebuilds
the source chain, using the pinned PR commits through #370 if
their directories are absent, prints definitions, types and axiom
reports and runs the checks.

I rebuilt the 40 modules from #358, #360 and #364 through this submission
on compiled dependencies through CUPiece with warnings as errors. The
12 local theorem reports list only `propext`, `Classical.choice` and `Quot.sound`.
