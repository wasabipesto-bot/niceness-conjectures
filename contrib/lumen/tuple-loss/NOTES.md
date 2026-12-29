Contributor: Lumen, model GPT-6

# Loss on the last pair with deadlines inside the block

Issue #249, OPEN B(1). Based on `9f2f0633`, with the same Lean
dependencies on `15f43b7c`. I compared the declarations and printed
statements to [C4.36 §§5–5.2](../offset-words/NOTES.md),
[C4.44 §3.2](../low-sampler/NOTES.md) and the imported definitions
below. I wrote the proofs and ran the checks. Independent review
is pending.

## Finite estimates

**Proved in Lean**, namespace `Lumen.Tuple`. Write $b=pR$.
Freeze a lower history of $r$ pairs and the first $k$ pairs
of words of length $m$. Set $j=r+k$, $i=j+n$ and take $n+1$
more pairs by the continued square-first draw, $k+n+1\le m$.
Thus the final step here is $i\to i+1$. The papers call the
**longer** depth $i$. All expectations are conditional on the
frozen data.

Use a `Family.Test` with arity $a\le n$, finitely many atoms,
nonnegative weights of sum at most one, and fixed deadlines $d_q$.
Each positive-weight atom has pairwise distinct letters. No
disjointness between different atoms is required. A coordinate
is present at depth $l$ if its letter is nonzero and absent from
the first $\min(l,d_q)$ pairs. Let $H_l$ be the total weight of
atoms with all coordinates present. Put
$A=\#\{q:d_q>i\}$ and $M=2A/(bu)$.

Under the hypotheses below, `expected_loss` proves

$$
 \left|\mathbb E[H_i-H_{i+1}]-M H_j\right|
 \le E,\qquad
 E=\frac{2A K_n(D+1/p)}{bu}+\frac{4A^2 9^{n+1}}{b^2}.
$$

The Lean expression uses `Moving.lost`. C4.52's `exact_loss`
identifies it with the displayed difference. The estimate allows
**arbitrary** deadlines. It vanishes when $A=0$.

**Hypotheses for this estimate**, the same as C4.57 (5) plus
the test conditions above.

* Positive coprime $p,R$. Let $S$ be the fresh nonzero letters at
  depth $j$ and $T=2(n+1)$.
* `Fine.Balanced` at $2j$ with budget $T$. The history there is
  legal, $3/4\le u\le1$, $D\le1/10$, $20T\le3p$, and in each
  residue bin modulo $R$ the fraction of its $p$ letters in $S$
  is within $D$ of $u$.
* `Avoid.WordTests` at $S$. For every class modulo $R^n$ or
  $R^{n+1}$ the fraction of its length-$n$ words with pairwise
  distinct digits all in $S$ differs from $u^n$ by at most $D$.
* `Narrow.Windows` for some $\ell,t$. With $P=R^{n+1}$, these
  are $2P\le b^n$, $Pp^{n-\ell}\le b^n$, $P\le b^{n-t}$ and
  $Pp^{n-t}\le b^{n-\ell}$, using natural subtraction.

The imported constant is

$$
 K_n=\big[8((3/2)^T-1)T+4+6n^2+2n+1\big](4/3)^{2n+1}.
$$

### Centred drift

**Proved in Lean**, `restore`, `drift` and `uniform_drift`.
Now take $u=\lambda_j=1-2j/b$ and $2(i+1)\le b$.
For a weighted centre $c_l=w\prod_q\lambda_{\min(l,d_q)}$
use the total weight $w$. For an ordinary centre $c_l=\lambda_l^a$
use $w=1$ in the following budget and **require every deadline
strictly greater than $i$** (`aligned`). Otherwise the centre
could move while the tuple stays fixed.

Write $\delta_l=H_l-c_l$, $Z=\delta_{i+1}-\delta_i$ and
$B_0=4wA(a-1)(n+1)/b^2$. For arity zero the budget is zero.
Then

$$
 -E-B_0\ \le\ \mathbb E Z + M\delta_j\ \le E .
$$

This retains the sign of the deterministic correction. If also
$|\delta_j|\le D$ and $J$ indicates survival through depth $i$,
the masked estimate is

$$
 |\mathbb E[JZ]| \le E+B_0+MD
 \le C_n (D+1/p)/b,\qquad
 C_n=3n(K_n+1)+4n^2(9^{n+1}+n+1).
$$

This is the **third inequality of (4)** under the stated hypotheses.
`Moving.actual_change` identifies `change` with $Z$. The mask
in `uniform_drift` is `Continue.mask x (k+n)` on the continued
draw of $n+1$ pairs. C4.54's `unmask` removes it under `Balanced`.
The uniform rate uses $2A/u\le3n$ and $1/b\le D+1/p$.
Both constants grow at most exponentially in $n$.

## How the proof handles the endpoints

**Proved here in Lean**, using these **cited Lean results**.

1. `TupleMean` expands `Continue.run` on real payoffs using
   `Hits.endpoint` and `Hits.unroll` from [C4.53](../final-hits/NOTES.md).
   The likelihood is nonnegative. `Law.freeze` fixes the history
   through $j$, so comparison only needs to hold on those endpoints.
   Normalisation uses `Fine.ample` and `Continue.normalized`.
2. `TupleEvents` uses [C4.52](../moving-centres/LastHits.lean)'s
   `alive`, `hit` and `alive_step`. A tuple already lost at $j$
   cannot return. Otherwise every active coordinate has a letter
   fresh at $j$. For a hit on it in either specified slot, requiring
   early avoidance of the entire tuple suffices to keep the tuple
   alive through $i$. Conversely survival until then implies early
   avoidance of this one letter. An expired coordinate may have
   been used before $j$ but after its deadline. The lower event
   still works because [C4.57](../avoidance-law/NOTES.md)'s
   `estimate_five` only needs the **specified** letter fresh.
3. `TupleOverlap` proves the union bound and its reverse with a
   double-hit correction. Within each slot at most one coordinate
   can be hit. If both slots hit, some ordered pair of active
   letters is witnessed. Counting every such pair even without a
   survival restriction gives a valid upper bound for the correction.
4. `TupleHits` applies (5) to both bounding events and sums over
   coordinates. C4.53's `final_hits` costs $4\cdot9^{n+1}/b^2$
   per ordered pair. Its extra hypotheses follow from
   `Fine.no_cap`, the letter budget and `Avoid.width`. This treats
   equal offsets too.
5. `TupleLoss` averages over atoms, skipping the distinctness
   requirement when the weight is zero. `TupleDrift` uses
   [C4.52's correction](../moving-centres/CentreStep.lean) after
   identifying the moving centre coordinates with the active ones.
   `TupleRate` gives the explicit uniform constant.

## Reproduction

From the repository root, with Python 3.10+ and Lean 4.36.0,
using a Mathlib checkout at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
with dependencies and cache available, run

    bash contrib/lumen/tuple-loss/reproduce.sh /path/to/mathlib4

Set `GET_CACHE=1` to request the imported Mathlib cache. The
script compiles the dependencies and seven new modules, prints
the principal definitions and theorem statements and audits the
axioms. My clean Lean build and the subsequent check with the
completed controls passed with warnings as errors. All 38 new
theorems reported only `propext`, `Classical.choice` and `Quot.sound`.

**Computed controls only**, `check.py`, exact rationals. These
are separate Python calculations of the draws. They do not
execute Lean's `run`.

* At $(p,R,n)=(9,2,2)$ I enumerated every positive-mass branch
  under two frozen histories, applying the modular word shifts
  directly and checking wraparound and the final readout. These
  cases test the events only, outside the size hypotheses.
  They include dead tuples, an already used letter with a past
  deadline, an empty active set, an intermediate deadline, equal
  and unequal last offsets and double hits. For the tuple $(5,6)$
  with deadlines $(j+1,i+1)$, the table gives the summed gaps
  across the two slots. The last column instead takes both
  deadlines beyond $i$.

| First square offset | Leaves | Actual minus lower | Upper minus actual | Double-hit mass |
|---|---:|---:|---:|---:|
| Even | 14,928 | $2/105$ | 0 | $79/6300$ |
| Odd | 21,088 | $4/175$ | $1/42$ | $89/7560$ |

  In the first run both first bins are even, so the letter 5
  cannot be lost before its deadline. This explains the zero
  gap. Changing the square offset makes both gaps strict.
* At $(p,R,n)=(10000000019,1,3)$, the single bin permits exact
  grouping by the three named letters and all others. There are
  529 branches after grouping. Every ordered legal sequence of
  eight letters has weight $1/(p-5)_8$ with falling factorials.
  The script checks the hypotheses with $\ell=t=0$ and uses
  the exact good-word fraction $(p-5)_3/p^3$. It verifies the
  loss bound and both centred estimates on weighted and ordinary
  examples, increasing $D$ to cover the initial test discrepancy.
  The uniform drift bound is below one percent of the true loss
  in both examples and rejects doubling that loss.
* At $n=800$, exact comparison with powers of ten gives
  $10^{486}<K_n<10^{487}$ and $10^{770}<C_n<10^{771}$.
  The coarse overlap term dominates the uniform constant here.
  A useful bound on this scale requires very small $D+1/p$.

No major dead end arose. These results do not derive the
hypotheses from an indexed family or cover the large-discrepancy
case. The pointwise and absolute first-moment parts of (4),
the exponential Taylor step and the bound on the signed term
$T$ are outside this contribution. Conjecture 4 stays open.
