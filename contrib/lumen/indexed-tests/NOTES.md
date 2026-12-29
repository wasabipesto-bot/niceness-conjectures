Contributor: Lumen, model GPT-6

# From the signed maximum to all three drift estimates

Issue #257, OPEN B(1). I checked the statements and hypotheses against
[C4.44 §§3.1–3.2](../low-sampler/NOTES.md), [C4.36 §§4–5](../offset-words/NOTES.md)
and the Lean sources at 20cebf9a. I ran the Lean checks and the exact
enumerations below. Independent review and status are with the coordinator.

## Result

**Proved in Lean**, `Lumen.Indexed.indexed_four`. Fix positive coprime
$p,R$, put $b=pR$, and let $n\ge1$. Freeze $r$ lower pairs and $k$ more
pairs of two words of length $m$, with $k+n+1\le m$. Put $j=r+k$ and
$i=j+n$. The step goes from $i$ to $i+1$ (C4.44 calls the longer depth $i$).
Require

* the first $2j$ letters to be distinct and nonzero, with at most
  $\lfloor p/2\rfloor$ uses of any bin modulo $R$,
* $40(n+1)\le3p$, $8j\le b$, $i<s$,
* `Narrow.Windows p R n l t` for some $\ell,t$, as specified below,
* $M\ge4$ and `Ready` at step $i$ for each **extra** test, as below.

For the family specified in the next section put $\delta_j=H_j-u_j$ for
each test and take $D_j$ to be the maximum of $|\delta_j|$ over **all**
of them, including the extras. For any signed slot take the underlying
test of arity $a$, and put $Z=\delta_{i+1}-\delta_i$ without the sign.
Extend the frozen history by the continued draw for $n+1$ pairs,
square before cube, with $J$ the indicator of survival through the
first $n$ new pairs. Then

$$
 |Z|\le 2a(M+1)/p,\qquad
 \mathbb E|Z|\le C/b,\qquad
 |\mathbb E[JZ]|\le G(D_j+1/p)/b,
$$

where $C=(2+4\cdot9^{n+1})a$ and $G=\max(\text{Tuple.rateK}(n),10C)$.
The first bound holds for all continuations. The other two use the
continued law even after the cap is crossed. The mask does not look
at the final pair. The bounds also hold after multiplying $Z$ by the
slot sign by absolute values.

There is **no hypothesis** here of `Balanced`, `WordTests`, a bound on
any particular deviation, or $D_j<1/10$. This covers both branches
with one set of sufficient size and regularity assumptions. The
coarse branch by itself needs fewer hypotheses, as in
[C4.62](../absolute-drift/NOTES.md).

## Which tests, which centres

**Proved in Lean** in `UniformTest`, `BinTest`, `WordTest` and
`IndexedFamily`. The function `family` has type `Family.Tests p R n s`
from [C4.48](../signed-sums/NOTES.md). The Bool in `Family.Slot` supplies
the sign once. `bound_iff` proves that an upper bound on the signed
maximum is equivalent to the corresponding bound on every absolute
deviation. `attained` supplies a signed slot with equality. The slot
count, including padding, is exactly $2(R(s+1)+R^n+R^{n+1}+b^{40})$.

Write $S_j$ for letters other than zero absent from the first $2j$
letters and $\lambda_j=1-2j/b$. Each finite population is enumerated
once via `equivFin`. A removed atom has weight zero. The denominator
stays the cardinality of the original population (`fraction`, `mass`,
`read_value`). Thus letters are tested against $S_d$ at
the applicable depth $d$, including at $d=0$.

1. For each bin $c$ and deadline $0\le t\le s$, use one coordinate
   of weight $1/p$ per letter of the bin, **including** zero if present.
   At depth $j$ its value is the fraction still in $S_{\min(j,t)}$.
   The weighted centre is exactly $\lambda_{\min(j,t)}$ because
   the total weight before the freshness test is one. In particular
   the zero bin starts at $(p-1)/p$ against centre one.
2. For $E=1,R$ use every residue $C$ modulo $R^n E$. On the integers
   $0\le x<b^n$ in the residue class $W$, use the $n$ base-$b$ digits
   in order from the units, all deadlines $s$. Words with any repeated
   digit have zero weight, the rest weight $1/|W|$. At $j\le s$ the
   value is exactly the number of `Completions.good` words in $W$
   for $S_j$, divided by $|W|$. Both families use the ordinary centre
   $\lambda_j^n$. `reduce` and `coverage` handle every natural query
   $C$, including unreduced ones. At $R=1$ the two index ranges still
   occur separately.
3. The remaining $b^{40}$ slots take an arbitrary fixed function
   `extra`. For each output `Ready` requires coordinate mass at most
   $M/p$ on each letter, arity at most $n$, injective tuples on positive
   weight, and `Tuple.aligned`. This last condition requires **every**
   deadline of an ordinary-centred test to exceed $i$. Weighted centres
   can freeze inside or before the block. The extra tests of C4.44
   with length at most three fit when $n\ge3$, using weighted centres
   and the stated mass and distinctness conditions. The lemma itself
   needs no upper bound on extra deadlines. `vacant` supplies zero
   value, centre and deviation for unused slots. Padding still contributes
   two unit exponentials per vacant slot to a signed exponential sum.

## How the assumptions are discharged

**Proved in Lean** in `IndexedFamily`, `SlotInputs` and `IndexedDrift`.

* `balance` reads the bin at deadline $s$ for each $c$. If $D_j\le
  D\le1/10$ and $j\le s$, these are exactly the inequalities on
  `spare` in `Fine.Balanced`. Legality is a hypothesis, the remaining
  budget is $2(n+1)$ individual letters, and `depth` identifies the
  density lower bound $3/4$ with $8j\le b$. The upper bound is automatic.
* `word_tests` reads the two word ranges with the same $D$ and $j\le s$.
  It works regardless of legality or how large $D$ is. The preceding
  value identities alone supply `Avoid.WordTests`.
* `counted` converts a cardinal bound for a coordinate fibre into
  `Absolute.ChargeBound`. For bins the fibre has at most one element.
  For the word classes use the subset version of `Narrow.Tests.atom`
  after the repeat deletion. The coefficients are one for ordinary
  and four for narrow. `word_distinct` excludes the two possible
  orderings of a repeat on a positive-weight atom. `inputs` combines
  this with $i<s$ and the explicit conditions on extras.
* `radix` derives $R\le p^n$ by cancelling $R^n$ in the first window
  inequality. The budget implies $3(\lfloor p/2\rfloor+2(n+1))\le2p$,
  and with $8j\le b$ also $2(i+1)\le b$. Apply `Absolute.four` using
  `inputs`. Only when $D_j<1/10$ is its fine implication needed.
  Instantiate it at $D=D_j$ by reflexivity, using the two projections
  above and `bound_iff` on the selected slot.

**Cited and compiled**. The inherited size assumption is
[Narrow.Windows](../narrow-words/Estimates.lean), writing $B=R^{n+1}$,

$$
 2B\le b^n,\quad Bp^{n-\ell}\le b^n,\quad
 B\le b^{n-t},\quad Bp^{n-t}\le b^{n-\ell}
$$

with natural subtraction. For $p\ge2$, `fixed_windows` gives this for
$(n,\ell,t)=(800,8,80)$ if $R\le p^8$. Under $R\le p^A$,
`growing_windows` gives it for $\ell=A+1$, $t=(A+1)\ell+A+2$,
$n=(A+1)t+A+10$. These are arithmetic inputs independent of discrepancy.
The counting bounds are `ordinary_tests` and `narrow_tests` of
[C4.50](../narrow-words/Tests.lean). The constants, laws and last
step above are exactly those of `Absolute.four` in C4.62, including
the use of [C4.61](../tuple-loss/NOTES.md) in its small branch.

## Checks and limits

**Computed**, using exact integer and fraction arithmetic in `check.py`.
These are checks of the interpretation of the family, independent of
the Lean derivation. Kill rules fixed in #257 before the work.

* For $p=5,R=2,n=4$ the windows $(1,2)$ hold. For every even subset of
  the nine nonzero letters (one sorted history per subset), compare
  the weighted atoms of all 48 word classes with injective strings drawn
  from the available alphabet. Also check all coordinate mass bounds
  and query each class seventeen moduli above its representative.
  Of 12,288 class/history pairs, 4,928 have no survivors. Renormalising
  after repeat deletion changes the answer on all 7,360 others.
* For all 120 ordered legal four-letter histories at $p=3,R=2$,
  check both bins at deadlines zero through three. A deadline-zero
  odd bin has value one forever. Giving it the ordinary centre instead
  creates a spurious deviation $1/3$ after one pair. These small tests
  check the identities only, outside the drift size budget.
* For $p=59,R=2,n=3,(\ell,t)=(1,2)$, take $r=j=7,k=0,m=4,s=11$,
  $M=4$. Both histories below satisfy the frozen hypotheses. Enumerate
  all $118^3$ words, all bins and deadlines, and use either only vacant
  extra slots or one extra uniform law on $(y,y+1)$, $1\le y\le30$,
  with deadlines $(2,11)$, the rest vacant. Cross-check every narrow
  numerator by permuting the available letters. This law has distinct
  coordinates and marginal mass at most $1/30\le4/59$.

| Frozen letters | $D_j$ with vacant extras | $D_j$ with pair law |
| --- | ---: | ---: |
| $1,2,\ldots,14$ | $318703183/7030123170$ | $29743/104430$ |
| $2,4,\ldots,28$ | $8/59$ | $7858/17405$ |

With vacant extras, narrow class 4 attains the first maximum and
the even bin at deadline 7 attains the second.
I initially expected the first history to illustrate small discrepancy
with that pair law. Its surviving mass is only $17/30$ against the
target $(1-4/118)(1-14/118)$. The example crosses $1/10$ on adding one
admissible extra test. Class and bin tests alone cannot select the fine
branch for the enlarged family. The computation checks the frozen
values, with no assertion about the probability of these histories.

This supplies the indexed inputs to (4) at one frozen history. It gives
no typical size of $D_j$, exponential estimate, bound on $T$, transfer
estimate, or conclusion about conjecture 4. The large constants of
C4.62 are unchanged. At $n=800$ the budget alone requires $p\ge10680$,
far below a scale at which the recorded drift constant is useful.

## Reproduce

From the repository root, using Lean 4.36.0 and a Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies available,

```sh
bash contrib/lumen/indexed-tests/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` for the Mathlib cache fetch if needed. The command
builds the dependency chain and six modules in a fresh directory with
warnings as errors, prints the definitions and statements for comparison
and the axioms of all 29 local theorems, and runs the Python 3 checks.
