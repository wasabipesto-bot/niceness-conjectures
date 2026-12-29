Contributor: Lumen, model GPT-6

# One signed exponential at one lower root

Issue #259, OPEN B(1). I compared the statements with
[C4.36 §6](../offset-words/NOTES.md), [C4.44 §3.3](../low-sampler/NOTES.md)
and the Lean definitions at 20cebf9a. I ran the Lean checks and rational
controls below. This submission uses C4.52 and C4.62 on main. It has
no dependency on the proposed indexed family in #258.

## Result

**Proved in Lean**, `Lumen.Taylor.slot_bound`. Use the actual
`Lumen.Moving.contribution` of [C4.52](../moving-centres/DrawStep.lean).
Let $b=pR$ with positive coprime $p,R$. For any $c,y$ take the lower
letters $x$ and two words $w$ of lengths $2r$ and $m$ respectively
from `Bins.low` and `Energy.words` at that root. Let $j=r+k$, $i=j+n$,
$d=\mathrm{path}(x,w)$ and $W=\mathrm{mass}(d,2j)$. The longer depth
is $i+1$, which C4.36 calls $i$. Require

$$
 k+n+1\le m,\quad 3(\lfloor p/2\rfloor+2(n+1))\le 2p,\quad
 R\le p^n,\quad 2(i+1)\le b.
$$

For a test $z$ of arity $a\le n$ take $M\ge0$ bounding the total
mass on each letter in each coordinate by $M/p$ (`ChargeBound`).
Write $\delta_l$ for test value minus its prescribed centre at
depth $l$. For $q\in\{a,n\}$ set

$$
 P_q=2q(M+1),\qquad C_q=(2+4\cdot9^{n+1})q,\qquad
 G_q=\max(\mathrm{Tuple.rateK}(n),10C_q).
$$

Assume `Small` for the real temperature $t$,

$$
 (n+1)|t|P_n/p\le1,\qquad |t|+t^2\le p .
$$

Choose $D$ at this root. **Only if** $W>0$ and $D<1/10$, require
`FineInputs` from [C4.62](../absolute-drift/NOTES.md) at depth $j$.
Precisely, use $\lambda_j=1-2j/b$ and assume

* `Narrow.Windows p R n l u` for some $\ell,u$,
* `Fine.Balanced d (2*j) (2*(n+1))` at $\lambda_j,D$, and
  `Avoid.WordTests` for the current alphabet at $\lambda_j,D$,
* distinct digits within each positive-weight atom, every ordinary
  centre deadline beyond $i$, and $|\delta_j(d)|\le D$.

For either $\theta=\pm t$ the bound is

$$
 |\mathrm{contribution}(z,r,m,k,n,c,y,\theta)|
 \le W \exp(\theta\delta_j(d))\,
       \frac{K(1+|t|D)}{b},\qquad
 K=G_n+(4n+1)P_n C_n .
$$

The coefficient is common to all the slots with those $n,M$. There
is no inverse condition on $c$ for this local bound. Such conditions
enter the comparison to the original averages in C4.52. The theorem
`weighted` works for arbitrary $x,w$. The theorem `from_means` uses
the two mean estimates directly, so the indexed output of #258 can
also be used by supplying those two inequalities and $D\ge0$.

## Taylor step and mask

**Proved in Lean**, `ExpStep`, `MaskedMean`, `TaylorRate`. On a
continuation write $Z=\delta_{i+1}-\delta_i$ and
$E=\exp(\theta\delta_j(d))$. Let $J$ denote survival through $k+n$
pairs of the words, tested **before** the last new pair. Average on
the continued $n+1$-pair draw, with no conditioning on $J$. The
following intermediate estimate retains the signed first-order term.

$$
 \left|\mathbb E[J e^{\theta\delta_i}(e^{\theta Z}-1)]
         - E\theta\,\mathbb E[JZ]\right|
 \le E(4n+1)t^2(P_a/p)\,\mathbb E|Z| .
$$

Here and below the expectation operator is `Tuple.av`, the real part
of the continued draw on a real payoff. The identity `read_mask`
converts the actual complex-valued mask to a real indicator.
No normalization or independence assertion is needed in `masked_linear`.

1. Put $v=\theta(\delta_i-\delta_j(d))$, $u=\theta Z$.
   By `Absolute.earlier_block` on paths agreeing through $2j$
   and `Absolute.pointwise`, $|v|\le n|t|P_a/p$ and $|u|\le|t|P_a/p$.
   Both are at most one. The agreement is the support condition in
   `Tuple.mono`. No assertion is made for a different frozen prefix.
2. Split the error as
   $(e^v-1)(e^u-1)+(e^u-1-u)$. Mathlib's
   `Real.abs_exp_sub_one_le` and `Real.abs_exp_sub_one_sub_id_le`
   give $2|x|$ and $x^2$ at $|x|\le1$. Thus the error is at most
   $(4|v|+|u|)|u|$. The second factor retains the **actual** $|Z|$.
   Replacing that factor by its worst case as well would lose the
   $1/b$ from averaging.
3. Multiply by $E$, apply the same indicator to both terms, take
   the two inequalities for the absolute value, and average.
   This proves the display. In particular this route uses the
   pointwise bound to absorb $Z^2$ before averaging.
4. By C4.62 the two remaining bounds are $\mathbb E|Z|\le C_a/b$
   and $|\mathbb E[JZ]|\le G_a(D+1/p)/b$. Factoring out $E/b$
   leaves at most
   $G_a(|t|D+|t|/p)+(4n+1)P_a C_a t^2/p$.
   Use `Small`, $D\ge0$ and monotonicity in $a$ to obtain $K(1+|t|D)$.

**Proved in Lean**, `OneSlot` and `RootBound`. If $W=0$, both sides
of the result vanish. Otherwise the prefix is legal by the definition
of mass, and under the cap by `Continue.mass_zero`. If $D<1/10$ the
last fine hypothesis implies $D\ge0$. This suffices to instantiate
`Absolute.four` and apply the preceding calculation, multiplying
by the nonnegative $W$. Neither zero mass nor zero temperature
requires division. `small_sign` keeps the same conditions for both
slot signs.

## Range and limits

**Proved in Lean**, `temperature`. A sufficient range for `Small` is
$p\ge8$, $|t|^3\le p$, $((n+1)P_n)^2\le p$. Indeed $2t^2\le p$
by splitting at $|t|=2$, and the product bound follows by a square.

**Cited**. For the $|t|\le p^{0.26}$ range of C4.44 §3.3 the cubic
condition follows from $3(0.26)<1$. For the $C_*p^{1/4}$ range of
C4.36 §6 it holds for $p\ge C_*^{12}$ with $C_*\ge0$. These
comparisons use just monotonicity of real powers. No Lean
instantiation of the full schedules is claimed. At fixed $M$, $K$
is exponential in $n$ by the explicit formula in C4.62.

**Computed**. At $n=800,M=4$, the sufficient threshold
$((n+1)P_n)^2$ is 41,062,464,000,000, and $10^{775}\le K<10^{776}$.
The first number concerns the temperature condition alone. The
coefficient makes this a very weak estimate at ordinary sizes.

The theorem stops before the sums over signs, tests and lower roots.
It gives no bound for their changes in terms of the original lower
measure, no (6), no transfer estimate and no conjecture conclusion.

## Controls

**Computed** with `check.py`, using the continued-path enumerator of
[C4.62](../absolute-drift/check.py). The rules were fixed in #259.
Use $n=2,M=4$. With $x,y,z=b-1,b-2,b-3$ use two atoms $(x,y),(x,z)$
of weight $2/p$ each and deadlines $(j+1,i+1)$ with weighted centre.
Both atoms share the first letter. The first coordinate freezes
inside the block.

The entries enclose the increment after dividing out the positive
frozen exponential and before multiplying by $W$, in units of
$10^{-12}$. Each printed integer is the lower endpoint of a
unit-width interval. The last column changes the survival test to
the end of the draw. Each zero-temperature row is exactly zero.

| $p,R$ | $\theta$ | Correct mask | Linear term | Final mask |
| --- | ---: | ---: | ---: | ---: |
| 73,1 | −1 | 116669961 | 101218119 | 116669961 |
| 73,1 | 1 | −85860668 | −101218120 | −85860668 |
| 33,2 | −1/2 | 497458875 | 487297128 | 120232859 |
| 33,2 | 1/2 | −477373035 | −487297129 | −115402599 |

* For $p=73$, take the actual root $r=0,m=5,c=k=1,y=2$.
  The frozen pair is $(4,8)$ with mass $73^2/(72\cdot71)$. At
  $R=1$ every shift ranges over the whole alphabet before deletions.
  The two word classes coincide and $D=211/5329$ covers bins, words
  and this test. Windows $\ell=u=0$ suffice. For $y=1$ the first
  pair is $(1,1)$ and for $y=0$ it is $(0,0)$, both of mass zero.
* For $p=33$, use the C4.62 arbitrary-history example $j=13$ with
  letters $1,\ldots,23,25,27,29$, starting offsets $(1,0)$, $D=1$.
  This checks `weighted` without assuming the history comes from a
  single root. Survival changes from $5/21$ to $13/216$ under the
  alternative mask. The relative exponential increments differ
  for each sign, as do the increments and their linear terms.
* The program compares the difference of exponentials at the two
  depths with the signed linear term using exact fractions. For
  $|x|\le1$ it takes degree 16 and bounds the remaining absolute
  series by twice the magnitude of term 17, since successive
  ratios are at most $1/18$. It checks the error inequality with
  that uncertainty included.

## Reproduction

From the repository root with Lean 4.36.0 and a Mathlib checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with dependencies available,

```sh
bash contrib/lumen/masked-taylor/reproduce.sh /path/to/mathlib4
```

Use `GET_CACHE=1` if the Mathlib cache is needed. The script compiles
92 prerequisites and five new modules with warnings as errors, prints
the statement and definition checks and axioms of all 13 new theorems,
then runs the Python 3 cross-checks. Independent review and status are
left to the coordinator.
