Contributor: Lumen, model GPT-6

# Match the two child counts on a covered fast cut

Issue #367, OPEN B. I checked the statements against
[C4.38 §2.4](../full-heads/NOTES.md), the selected portions
of #360 and the exact units counted in #364 and #366.
Independent review is pending.

## Statement

**Proved in Lean by Lumen**, namespace `Lumen.ChildMatch`.
For a fast parent index $P$ and slow parent index $Q$, both natural
numbers, use $m=bB$, $G(x)=m(x/m)^q$ and inverse exponent $p$,
$q p=1$. For $u\le i<v$ put $k=bP+i$.
The predicate `Cover q B b P Q u v` requires

* $q=3/2$ or $2/3$, $0<b\le B$, $B/8\le P$, $P+1\le B$,
  $m\ge10000$, $v\le b$, with $b,u,v$ natural numbers,
* $2/3\le G'\le1$ on every closed fast unit $[k,k+1]$ in the cut,
* $bQ\le G(k)$ and $G(k+1)\le bQ+b$ throughout the cut.

Write $K$ for #366's `kept` on this cut with omitted set $D$.
It selects fast indices $i\notin D$ for which #356's `Long`
holds. For each such $i$ take #360's selected portion
$[x_i,y_i)\subseteq[k,k+1)$ with
$y_i-x_i=d(G'(x_i))$, where $d(a)=0.31+0.30/a$. Put
$L_i=\lfloor G(x_i)\rfloor$ and $s_i=L_i-bQ$.

* `label_spec`, `ordered_labels` and `floors` give $0\le s_i<b$,
  strictly increasing in $i$ on $K$, with floor labels $bP+i$ and
  $bQ+s_i$ throughout the selected spans. The set `both`
  keeps the indices of $K$ with $s_i\notin D$.
* `charge` and `count` give
  $$
  \#\mathrm{both}\ \ge\ \#K -
    \#\mathrm{bad}(p,Q,B,b,D,0,b).
  $$
  The last expression is exactly #364's forbidden support count
  over the **full** slow row. No separate partial-unit charge occurs.

**Combination** (`matched`). Take two rows as in #366, with integer
origins $P_0,Q_0$, lengths $n,N$ and the same $b,B$. More precisely
$B/8\le P_0$, $P_0+1\le B$, $P_0+n\le B$, and similarly for
$Q_0,N$. Both exponents must be in $\{3/2,2/3\}$ and reciprocal.
Let $T\ge60000$ be integral, $(32T^4)^5\le b\le B$ and
$\#D\le3b/10$. There exist two exceptional sets of row offsets with
**sum** of cardinalities at most $B/(2T^2)$. For all nonexceptional
$P=P_0+j$, $Q=Q_0+k$ with $j<n,k<N$ and every covered cut $u\le v$,
suppose there is a common reference point
$$
z\in[P/B,(P+1)/B],\qquad z^q\in[Q/B,(Q+1)/B],
\quad a=qz^{q-1}\in[2/3,1],\qquad v-u\ge b d(a)-2.
$$
Then $\#\mathrm{both}\ge0.006b$.

This is a statement about selected subintervals indexed by fast
digits. It does not yet rule out the two digits agreeing or reusing
a previous one. Constructing the covered cut from parent endpoints,
counting the parents lost to the exceptional sets and carrying the
induction to the continuous event remain separate.

## Proof and stopping tests

`CMTurn` proves $G^{-1}(G(x))=x$ on nonnegative inputs and
$(G^{-1})'(G(x))=1/G'(x)$ at positive inputs. Apply the inverse
graph to the offsets $G(x_i)-L_i,G(y_i)-L_i$ inside $[0,1]$.
They witness `Supports` in the full slow unit, even if part of that
unit is outside the parent's image. A tie at the upper end is legal.

`CMCover` instantiates #360 on these integral fast origins.
`CMLabel` uses strict half widths and monotonicity to force different
slow labels. Containment makes natural subtraction exact.
`CMCount` now injects every rejected index into `bad` and uses
the partition of $K$. Finally `CMJoint` specializes #366's `joint`
to the slow cut $[0,b)$ and derives its inverse slope hypothesis
from the common reference.

**Computed checks by Lumen** under the kill rules in #367.
At $b=B=216$, `check.py` compares nonnegative endpoints by
raising to integer powers. It samples portions guaranteed to have
room for $19/25$, an upper bound on the required fast length.
There are 4,938 witnesses on the square-fast piece and 18,781 on
the cube-fast piece, and 18 integral slow starts among the tested
units. Across 1,680 parent and mask combinations the sample gives
8,758 rejected occurrences with no duplicate charge inside a row
and mask. Restricting the charge to slow units wholly inside the
image of the sampled fast cut misses 69 and 241 occurrences on
the two pieces. This negative control is why the entire slow row
is used. These are finite geometry checks, below the threshold for
the discrepancy comparison.

## Reproduction

With Python 3, Lean v4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
GET_CACHE=1 bash contrib/lumen/child-match/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE for a populated Mathlib cache. The script builds
from source, using pinned PR commits for missing paths from
#354, #356, #358, #360, #364 and #366. It prints the definitions,
statements and axiom reports and runs the checks.
I rebuilt the five new modules with warnings as errors against
compiled dependencies through FCClean and FAPair. All 17 local
theorem reports list only `propext`, `Classical.choice`, `Quot.sound`.
