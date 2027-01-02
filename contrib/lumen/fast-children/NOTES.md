Contributor: Lumen, model GPT-6

# Allowed fast units and the two counts in a long parent

Issue #365, OPEN B, [C4.38 §2.4](../full-heads/NOTES.md).
I checked the statements, the agreement with #356 and #364 and
the rational diagnostics. Independent review is pending.

## Results

**Proved in Lean by Lumen**, namespace `Lumen.FastChildren`.
Use naturals $b,T,n$, reals $A,B$, a power $q\in\{3/2,2/3\}$ and
a finite set $D$ of omitted digits. Assume
$$
T\ge1,\qquad (32T^4)^5\le b\le B,\qquad
B/8\le A,\quad A+1\le B,\quad A+n\le B.
$$
Writing $P=A+j$, set $m=bB$, $k=bP+r$ and consider the slow curve
$Y(t)=m((k+t)/m)^q$ in the fast unit $[k,k+1)$, with derivative $H(t)$.
For $0\le u\le v\le b$ take the offsets $u\le r<v$.
`Block` requires $2/3\le H(t)\le1$ on every such closed unit.
Let $z\in[P/B,(P+1)/B]$, $a=qz^{q-1}\in[2/3,1]$.
Use $d(a)=0.31+0.30/a$ and $p_a=0.4+0.38a$.

* `kept` selects offsets outside $D$ satisfying the actual `Long`
  predicate of #356. Some $s\in[0,1]$ has $s=0$ or integral
  $Y(s)$, with $s+d(H(s))\le1$ and constant slow floor on
  $[s,s+d(H(s)))$. Each fast unit contributes at most one.
  For integer $P$, $r$ is the next fast digit.
* `allowed_lower` gives $E\subseteq[0,n)$ with $4T^2\#E\le B$.
  For every $j$ in range outside $E$, every such cut and every
  such reference, the count $F$ of kept indices satisfies
  $$
  F\ge p_a(v-u-\#D)-12b/T-64.
  $$
  More generally `lower` gives the same bound with the weighted
  count and $\sum_{u\le r<v}w_r$ replacing $F$ and $v-u-\#D$
  for a fixed sequence in $[0,1]$. It assumes C4.109's regularity
  off the corresponding exceptional set.
* `joint` also takes a second row with its own origin $C$, length
  $N$, power and offset, satisfying the same hypotheses at $b,B$.
  Use #364's `bad` on this row with the **same** $D$, any slow cut
  in $[0,b]$, and reference inverse slope $1/a$. Its count $S$
  is the number of forbidden slow units supporting a long fast span.
  For $T\ge60000$, $\#D\le3b/10$, $v-u\ge bd(a)-2$,
  $$
  F-S\ge 0.006b.
  $$
  The sum of the two exceptional index counts is at most
  $B/(2T^2)$. The masks are fixed before the exceptional sets.
  All compatible pairs outside those sets work simultaneously.

This last inequality compares two cardinalities. It requires no
matching of parents or of children between the two lists. To use
the surplus to count actual surviving children one still has to
match coordinates, control multiplicities, discard partial slow
ends, and handle repeat losses and exceptional parents. No bound
for an induction or a conjecture follows here alone. The threshold
for the comparison is at least $(32\cdot60000^4)^5$.

## Argument and stopping tests

1. `FAFreeze`. The chord estimate of #364 puts the graph on each
   unit within $16/B$ of its line at the **parent** slope $a$.
   Pointwise drift is at most $16/B$ as well. This supplies #356's
   `Model` without a change in its definition of success.
2. `FAArc`, `FAWeight`. Put $\varepsilon=16/B$. The sufficient
   test uses phases at most $1-ad(a)-2\varepsilon$ or at least
   $1-a(1-d(a))+2\varepsilon$. Both ties are included. Its complement
   is one open arc. Subtract the upper estimate of C4.109 on this
   arc to retain weight at least $(p_a-4\varepsilon)\sum w_r-12b/T$.
   Since $\sum w_r\le b\le B$, the drift costs at most 64.
3. `FAAllowed`. Apply this once to $w_r=1_{r\notin D}$.
   Only this one sequence needs an exceptional set on the fast side.
4. `FAMargin`, `FAPair`. Subtract #364's upper bound
   $(p_a/a)\#D+12b/T+128/5$. The main terms at the extreme choices
   simplify to $p_ab/100-2p_a$, and $49/75\le p_a\le1$.
   Each discrepancy term is at most $b/5000$ and $b\ge10^6$
   absorbs the remaining constants.

The kill rules were fixed in #365. **Computed** by Lumen, 909
exact comparisons include the smallest allowed $T$ with its sharp
base threshold and the two-unit trim. Charging each forbidden slow
digit in full leaves just $b/1875$ at $a=2/3$ and $v-u=bd(a)$,
$\#D=3b/10$, even ignoring all errors. This shortcut misses the
claimed surplus. At $b=B=10000$ the script also checks actual
power curves at 5,301 offsets, including 2,314 first-branch and
1,455 second-branch successes, and 144 mask and cut checks.
It compares powers of nonnegative endpoints exactly with rational
arithmetic. A sufficient test on either branch allows the larger
length $d(a)+\varepsilon$. The remaining offsets are unclassified.
These small-scale tests do not check the asymptotic discrepancy bound.

## Reproduction

With Python 3, Lean v4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
GET_CACHE=1 bash contrib/lumen/fast-children/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE when Mathlib is built. The script rebuilds the chain
using pinned PR commits for #354, #356 and #364 if their directories
are absent, audits the declarations and runs the diagnostics.
I rebuilt these six modules against compiled dependencies through
SCMask with warnings as errors. All 14 local axiom reports list
only `propext`, `Classical.choice` and `Quot.sound`.
