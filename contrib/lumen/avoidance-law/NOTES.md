Contributor: Lumen, model GPT-6

# Earlier avoidance and a hit in either final slot

Issue #245, OPEN B(1). This is the assembly of
[C4.36 §5.1 (5)](../offset-words/NOTES.md) in Lean. The draw
uses the actual shifts, including both letters of the last pair.
I wrote the proofs and controls, checked the theorem statements
against the recorded text and ran the command below. Independent
review is pending. The base is `e11ac531`. The inputs have since
been recorded as C4.53, C4.54 and C4.56.

## Statement and hypotheses

**Proved in Lean, `Lumen.Avoid.estimate_five`.** Let $b=pR$, with
$p,R$ positive and coprime. Start with $r$ fixed lower pairs and
two words of length $m$ with $k$ pairs frozen. Draw $n+1$ further
pairs by C4.51's continued law, $k+n+1\le m$. Let $S$ consist of
the unused nonzero letters at the start. Let $P$ be the probability
that the first $n$ new pairs avoid $F$ and the specified slot of
the last pair hits $z$, where $z\in S\cap F$ and $|F|\le n$.
The other last letter may belong to $F$. Take `second = false`
for the square and `true` for the cube, always drawn square first.

Write $T=2(n+1)$ for the new letter count and $N=T-1$.
The result is

$$
 |buP-1|\le K_n(D+1/p),\qquad
 K_n=\left[8((3/2)^T-1)T+4+6n^2+2n+1\right](4/3)^N .
$$

The left side is a relative error at $1/(bu)$, with $u$ the
starting target fraction ($\lambda_{r+k}$ in the application).
No hypothesis is made on the two final offsets being different.
All additional hypotheses follow.

* `Fine.Balanced` at letter $2r+2k$ with budget $T$. The initial
  history is legal (distinct nonzero letters), $3/4\le u\le1$,
  $D\le1/10$, $20T\le3p$, and for every residue modulo $R$ the
  fraction of its $p$ letters belonging to $S$ differs from $u$
  by at most $D$. This includes the deletion of zero.
* `WordTests`. For every ordinary or narrow class $W$ of length $n$,
  the fraction of its words having distinct digits all in $S$ differs
  from $u^n$ by at most $D$. The classes are the integers in
  $[0,b^n)$ congruent to a given residue modulo $R^n$ or $R^{n+1}$.
  These are the two length-$n$ test families of C4.36 §4.
* `Narrow.Windows p R n l t`. Put $J=R^{n+1}$. The four conditions
  are $2J\le b^n$, $Jp^{n-l}\le b^n$, $J\le b^{n-t}$ and
  $Jp^{n-t}\le b^{n-l}$ with natural subtraction. For example
  C4.50's `fixed_windows` supplies these at $n=800,l=8,t=80$
  for $p\ge2,R\le p^8$.

The following more precise inequalities also hold for larger $F$.
Write $f=|F|$, $c=n^2+5nf+2n+1$ and

$$
 E=4((3/2)^T-1)(D+T/p),\qquad
 \delta=R/p^n+3D+c/p .
$$

**Proved in Lean, `with_rounding` and `precise`.** Under the same
hypotheses except $f\le n$,

$$
 |buP-1|\le (2E+\delta)/u^N,
 \qquad |buP-1|\le E+(1+E)\delta/u^N .
$$

The second form avoids amplifying the leading density error by
$u^{-N}$. This matters when the discrepancy is very small.

## How the parts fit

**Cited and imported in Lean.** [C4.47](../projected-draw/NOTES.md)
provides `path`, `legal`, `fresh`, `spare`, `size_bin`, `freeze`
and the square and cube readouts. [C4.49](../adjacent-draws/NOTES.md)
provides the independent proposal tree `roll`. [C4.51](../continued-draw/NOTES.md)
provides `run`, the square-first continued draw. Its normalization
under these hypotheses is `Fine.certain` of
[C4.54](../fine-density/NOTES.md). C4.54's `transfer` compares $u^T$
times the continued expectation of a nonnegative payoff with the
proposal expectation restricted to legal endpoints. The absolute
difference is at most $E$ times this restricted expectation.
[C4.53](../final-hits/NOTES.md) supplies `unroll`, `uniform_blocks`
and `last_digit`. [C4.50](../narrow-words/NOTES.md) supplies
`earlier`, `ordinary`, `nonempty_narrow` and the rounding inequalities
`counts`. [C4.56](../legal-completions/NOTES.md) supplies the
predicates on full words, the count `full_hit` and `other_slot`.

**Proved in Lean, PathEvent and EventLaw.** The alphabet is the image
under `Fin.val` of the fresh letters. `read_digit` reads every digit
of a block starting at $k$, and `fresh_block` characterizes freshness
after $i$ more pairs by membership in the initial alphabet and absence
from both new prefixes. By `legal_block`, legality of the endpoint is
equivalent to both words being internally valid in that alphabet and
having no common digit. The induction uses `fresh_pair` so the cube
also excludes the square at the same step.

`identify` combines legality with `pick`, the event defined on actual
endpoint digits. This yields C4.56's `event` with the selected word
first. The initial alphabet is fixed on the support of the proposal
by `freeze` and `same_alphabet`. In `proposal`, unrolling both sides
allows use of `restricted` exactly on that support. The block averages
then follow from `uniform_blocks`. Swapping the two reference words
for the cube slot gives the same count with the classes exchanged.
In particular the restricted proposal mass is exactly
$M=H/p^{2(n+1)}$, where $H$ counts the full ordinary word pairs of
C4.56. There is no conditioning on survival or on the event having
positive mass.

**Proved in Lean, ScaleCount and CountLaw.** `bin_card` identifies
the residue count in $S$ with the actual spare count. `bin_limits`
takes the smallest and largest of these counts, $L,U$. Both
$L/p,U/p$ lie within $D$ of $u$, and $U\le p$.

Let $X$ be the narrow prefix class forced by $z$ and $Y$ the other
ordinary prefix class. Let $a_1,a_2$ be the respective fractions
passing the internal tests, and $q=H/(p|X||Y|)$. By C4.56 and
`divided`,

$$
 0\le q\le1,\qquad a_1 a_2 L/p-c/p\le q\le a_1 a_2 U/p.
$$

Since all fractions are in $[0,1]$, `prod_error` and `interval`
charge one $D$ for each of the three factors. Hence `prefix_bound`
gives $|q-u^N|\le3D+c/p$. Now $bM=Vq$ for $V=R|X|/p^n$ by
`scale_identity`. Using `rounded`, $|V-1|\le R/p^n$ and $V\le2$.
Consequently `reference` gives $bM\le2$ and $|bM-u^N|\le\delta$.

**Proved in Lean, RelativeHit and Avoidance.** Apply `transfer` to
the indicator of `pick`. The density includes the **entire** last
pair, so the reference count can be used for either slot without
assuming a marginal law for the second draw. By `combine`,

$$
 u^N |buP-1|\le bM E + \delta .
$$

Use $bM\le2$ or $bM\le u^N+\delta$ to get the two displayed
rounding-sensitive estimates. When $z\in F$ and $f\le n$, $n\ge1$.
`extra_width` proves $Rp\le p^n$ from the windows alone in this
case. If $t=0$ the cross condition forces $R=1$. Otherwise the top
condition gives $R^{n+1}\le b^{n-1}$. Thus $R/p^n\le1/p$.
`density_le` and `ref_le` absorb the remaining terms, and
$u^{-N}\le(4/3)^N$ gives `estimate_five`.

## Verification

Run from the repository root with a cached Mathlib v4.36.0 checkout
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
bash contrib/lumen/avoidance-law/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` to request the imported cache first. The script
rebuilds the dependencies and six new files in an empty output
directory using Lean 4.36.0 with warnings as errors. It prints the
principal statements and the axioms of each new theorem, then runs
the exact Python controls (3.10+). My clean run passed all 31
new theorems. Their axioms are a subset of `propext`,
`Classical.choice` and `Quot.sound`.

**Computed controls only.** In `check.py` the lower history is
$(1,2)$, the frozen pair is $(3,4)$ and the block leaves one further
digit above it. The direct enumeration uses every sequence of the
actual modular shifts with wraparound. It checks the digit readout,
legality and both hit counts grouped by sequential probability
denominator. An independent enumeration groups the letters by
residue modulo $R^{n+1}$, which determines their effect on every
later offset. It withdraws copies for distinctness. The prefix
choices exclude $F$ but still count its available letters in the
denominators. For the final pair the unpinned bin loses one choice
exactly when the offsets coincide. This method also counts the
word tests by class and permits large parameters. All inequalities
use exact fractions. Printed decimal values are for orientation.

| $p,R,n$ | Check | Result for the two slots |
|:---|:---|:---|
| 5,12,1 | direct and grouped, outside hypotheses | both hit counts zero |
| 5,4,1 | direct and grouped, outside hypotheses | counts 4 and 7 |
| 7,4,1 | direct and grouped, outside hypotheses | counts 40 and 19 |
| 9,2,1 | direct and grouped, outside hypotheses | counts 48 and 48 |
| 27,1,1 | both methods and estimates | counts 7980 and 7980 |
| 61,2,3 | grouped and estimates | relative errors about 0.10135 and 0.10133 |
| 10000001,2,3 | grouped and estimates | both relative errors about $6\cdot10^{-7}$ |

The last two rows use $z=7$, $F=\{7,8,11\}$ and windows $(1,2)$.
In the largest row both kinds of offset pairs occur, and the other
last letter sometimes belongs to $F$. The uniform bound is below
0.00554 and rejects both dropping the event and doubling its
probability. In the preceding two rows with estimates the uniform
bound exceeds one.

**Computed size check.** Set $x=D+1/p$, $e=4((3/2)^T-1)T$ and
$d=4+6n^2+2n+1$. The script evaluates the sufficient bounds
$K_n x$ and $ex+(1+ex)(4/3)^N d x$ by rational arithmetic.
For $x=10^{-a}$ the smallest nonnegative integer $a$ making each
bound less than $1/10$ is as follows.

| $n$ | Uniform | From `precise` |
|---:|---:|---:|
| 800 | 488 | 287 |
| 1129 | 686 | 403 |

These thresholds suffice for the estimates. The actual errors may
be much smaller. Nothing here makes $D$ small. The starting bin
and word inequalities are explicit hypotheses. Connecting them to
an indexed test family, §5.2, the signed drift and the Taylor step
remain open here. Conjecture 4 remains open.
