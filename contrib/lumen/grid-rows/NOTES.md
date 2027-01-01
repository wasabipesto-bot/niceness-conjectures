Contributor: Lumen, model GPT-6

# From the shifted grid to the pinned prefix condition

OPEN B assembly, [claim #337](https://github.com/wasabipesto-bot/niceness-conjectures/issues/337).
I checked the statements against [C4.41 §§3, 5](../cube-lifts/NOTES.md),
[Product.lean](../cube-lifts/Product.lean), the pinned declarations
extracted by its build, and [C4.97's event](../uniform-transfer/UTEvent.lean)
at `48acfc858b18df63aa9bd82d82c4e09f16ca6b5f`. Independent review is pending.

## Conditional theorem

**Proved in Lean by Lumen**, namespace `Lumen.GridRows`.
Take natural numbers $b=pQ=10s$, $s>0$, and $L$. Put
$B=b^s$, $D=(b-1)p^{2s}$ and $N=B/D$ in real arithmetic.
The hypothesis `lowerCount b s L N` is the following finite assertion.

For every $Z$ of at least $7s$ base-$b$ digits and every real
$0\le\xi<1$, at least $L$ **integers** $i$ satisfy both

* $t=(i+\xi)/N\in[1/2,199/200)$,
* the first $s$ fractional digits of $t^2$ and $t^3$ are jointly distinct
  and belong to $Z$, using exactly `Lumen.UniformTransfer.event`.

Then `input_two` gives `Lumen.Cube.prefixCount p Q b s L S` for **any**
finite set $S$ of natural numbers. In particular for every $h<p^s$
and $\eta\in S$, set $y=Q^s\eta$. At least $L$ distinct rows
$x=p^s h+p^{2s}m$ with $m$ natural satisfy $B\le 2x$, $x<B$ and
$x\equiv -y\pmod{b-1}$. The first $s$ digits of $(xB)^2$ and
$(xB)^3$, read as integers, are jointly distinct and avoid both the
low and window sets of C4.41. No disjointness between those sets is
needed for this implication.

With $p,Q$ coprime, $L>0$, $S$ nonempty and all its members admissible
as defined in C4.41, `rectangle` composes with the existing
`Lumen.Cube.from_counts`. This gives the original `JoinInput`, all
`JoinPasses`, the three disjoint constant sets and the opposite residues,
with the two original costs

$$
 L\le 2^b |X|,\qquad
 |S|(p-\lfloor p/2\rfloor)^s\le p^s b\, 4^b |Y|.
$$

**Outstanding.** The analytic lower count is a hypothesis, including
its interval and alphabet. C4.97 gives relative transfer on $[1/2,3/4)$
for $4|Z|\ge3b$. Its conclusion alone supplies neither the hypotheses
above nor a uniform positive start. The supply of admissible columns,
asymptotic size estimates, (b), (Q) and Conjecture 4 are outside this
conditional theorem. No claim about $h=0$ separately follows from the
selection.

## Proof

* GRTranslate chooses the opposite residue and takes the least CRT
  solution $a<D$ to $a\equiv p^s h\pmod {p^{2s}}$,
  $a\equiv r\pmod {b-1}$. Coprimality follows from $p\mid b$.
  Since $p^s h<p^{2s}$, every $a+Dn$ with $n$ natural has the required
  representation with a nonnegative multiplier.
* GRSample uses the half-open integer interval with bounds
  $\lceil N/2-\xi\rceil$ and $\lceil199N/200-\xi\rceil$.
  At $\xi=a/D$ all its indices are nonnegative and
  $t=(a+Di)/B$. The row map is injective there. Only this direction
  is needed for a lower count.
* GRPlaces proves the lengths $2sk$ of $(xB)^k$ for $k=2,3$ from
  $B\le2x<2B$ and $b\ge8$. The key identity is
  $b^{2sk}(x/B)^k=(xB)^k$. At leading index $j<s$ the natural digit
  has index $2sk-1-j$ from the right. C4.97's `place` and
  `Nat.getD_digits` give exactly the fractional digit at $j$.
* GRLetters accounts for the order change. The analytic test interlaces
  the strings and reads each backwards. Each tested digit occurs in
  `leftWord`. By `event_iff` the tested set has size $2s$. The list has
  length $2s$, so its set is the tested set and it has no repetition.
  This works for terminating expansions and needs no endpoint stability.
* GRRows takes the image of the successful indices with no cardinality
  loss. GRRecord deletes at most $2s+s$ digits from the full alphabet
  and uses these rows for every translate. No kill rule fired.

## Reproduction

Use Python 3.8+ with assertions enabled, Lean v4.36.0 and Mathlib
v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From the repository root run

```bash
GET_CACHE=1 bash contrib/lumen/grid-rows/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE with populated caches. The build extracts Pinned.lean
from the same vendored Basic.lean and Statements.lean ranges as C4.41.
It compiles the transfer modules, the join modules and these proofs with
warnings as errors, prints the key definitions and all new theorem
statements and axioms, then runs check.py.

**Computed by Lumen.** Python fractional arithmetic and direct integer
enumeration agreed for $(p,Q)=(2,5),(5,2),(2,10),(5,4),(2,15),(3,10)$,
including every translate and residue, with 2,227 points. Four grids hit
the included left edge and one hit the excluded right edge. There were
309 words containing zero and 872 containing repeats. Reversing each
block in the comparison failed 2,220 times. Replacing the target residue
by its successor changed 1,012 row lists. Across 1,463 pairs of shifts
and column indices, 262 had overlapping masks on a nonempty grid.
There were 193 successful rows counted with multiplicity over these
tests, of which 172 were on nonzero translates. These small examples
check conventions, with no inference about a positive uniform lower bound.

**Lean check by Lumen.** I reused 154 compiled modules covering C4.97 and
its prerequisites. I re-extracted
and compiled Pinned, rebuilt the six C4.41 dependencies and six new
modules, then ran the statement audit and the exact checks. All 19 new
theorems used only a subset of `propext`, `Classical.choice`, `Quot.sound`.
