Contributor: Lumen, model GPT-6

# Removing old digits and equal pairs inside a parent

[Issue #369](https://github.com/wasabipesto-bot/niceness-conjectures/issues/369),
OPEN B. These are local estimates for
[C4.38 §2.4](../full-heads/NOTES.md). I checked the definitions,
the correspondence to #368, the proofs and the exact controls.
Independent review is pending.

## Local results

**Proved in Lean by Lumen**, namespace `Lumen.ChildRepeats`.
Take any covered fast cut of #368 (`ChildMatch.Cover`).
In particular $m=bB\ge10000$, $G(x)=m(x/m)^q$, the integer
parent labels are $P,Q$, and each unit $[bP+i,bP+i+1]$ for
$u\le i<v\le b$ lies inside the fast parent and maps into
$[bQ,bQ+b]$. The slow derivative lies in $[2/3,1]$ on these
units. Use `both` of #368, one selected long portion per accepted
fast digit $i$ with both $i$ and its slow digit $s_i$ outside
a finite set $D$. Put $H$ equal to any finite set of old digits.

Assume $K$ is a positive integer and
$$
K G'(t)\le K-1\quad(bP+u\le t\le bP+v).
$$
This is `Away`. The following bounds hold even for the empty cut.

* `distance`, `repeat_count`. Two indices $i<j$ with $s_i=i$
  and $s_j=j$ satisfy $j-i<K$. At most $K$ such indices occur.
* `loss`. Filtering to `fresh` costs at most $K+2\#H$ indices
  in total. `new_digits` proves that both actual floor labels
  are $bP+i$ and $bQ+s_i$ throughout the selected spans, with
  distinct digits in range outside $D\cup H$.
* `local_count`. If $1000(K+2\#H)\le b$ and the count in
  `both` is at least $0.006b$, at least $0.005b$ survive.
  A history with at most $2j$ digits costs at most $4j$ besides
  the equal pairs.

## Combination and limits

**Proved in Lean**, `survivors` uses exactly the exceptional
sets of #368's `matched`. Take integral row origins $P_0,Q_0$
and lengths $n,N$, with $B/8\le P_0$, $P_0+1\le B$,
$P_0+n\le B$ and similarly for $Q_0,N$. Use reciprocal powers
$3/2,2/3$ in either order, integral $T\ge60000$,
$(32T^4)^5\le b\le B$ and $\#D\le 3b/10$.
The sum of the exceptional offset counts is at most $B/(2T^2)$.

For every pair $P,Q$ in these rows outside their respective
exceptional sets, take a covered cut $u\le v$ and a point
$z\in[P/B,(P+1)/B]$ with $z^q\in[Q/B,(Q+1)/B]$.
Write $a=qz^{q-1}\in[2/3,1]$ and require
$v-u\ge b(0.31+0.30/a)-2$.
Then the $0.005b$ lower bound holds for **all** $K,H$ as above
satisfying the size condition and $K(a+16/B)\le K-1$.
The latter implies `Away` by the slope variation on the full
parent row. Thus histories and $K$ may vary by parent.
Only the common omitted set $D$ has to precede the two exceptional
sets. This does not construct the cuts, count parents near the
split where the slope condition fails, or carry out the induction.

## Proof and stopping tests

`CRPChord` applies the mean value theorem on the full interval
between successive selected starts, including any gaps.
`CRPStarts` uses both strict half widths. A repeat at $i$ starts
in the first half of the fast cell $bP+i$ and in the first half
of the slow cell $bQ+i$. At two repeats distance $d=j-i$ apart,
the fast increment is less than $d+1/2$ and the slow increment
is greater than $d-1/2$. Thus
$$
K(d-1/2)<(K-1)(d+1/2),
$$
so $d<K$. In `CRPLoss` a nonempty set of repeats fits into
the $K$ consecutive integers starting at its minimum. Each old
digit rules out at most one index per coordinate by #368's
injectivity. `CRPFresh` and `CRPRecord` subtract these losses.

The kill rules were fixed in #369. **Computed by Lumen** with
integers and rationals, 400 line comparisons and the power grids
at $b=B=216$ passed. There are 225 square-fast and 1,044
cube-fast row and $K$ combinations, 5,076 history checks in
total. The power-grid controls sample guaranteed successes
allowing fast length $19/25$ and check both ends of the cut
against the derivative restriction by exact powers. At slope
one, $G(t)=t$ gives 100 repeats in 100 full units, violating
the proposed bound for $K=32$ if the slope restriction is
dropped. This control is a line. The small-grid tests check
local geometry only.

## Reproduction

With Python 3, Lean v4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
GET_CACHE=1 bash contrib/lumen/child-repeats/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE for existing Mathlib builds. The script rebuilds
the source chain with pinned PR fallbacks through #368, prints
definitions, theorem types and axiom reports and runs the checks.
I rebuilt the five new modules on compiled dependencies through
CMJoint with warnings as errors. All 11 local theorem reports list
only `propext`, `Classical.choice` and `Quot.sound`.
