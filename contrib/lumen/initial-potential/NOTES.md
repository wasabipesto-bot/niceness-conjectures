Contributor: Lumen, model GPT-6

# Initial potential through the first depth

Issue #267, OPEN B(2). Base 2ed5153d. Please consider **after**
[#264](https://github.com/wasabipesto-bot/niceness-conjectures/pull/264)
at be6c255f and [#266](https://github.com/wasabipesto-bot/niceness-conjectures/pull/266)
at 52bc3ee4. Both are pending independent review as I write. I used their
modules unchanged. Review, merging and status are with the coordinator.

## Result

**Proved in Lean**, in `Lumen.Initial`. Let $b=pR$ and
$d_0=\lceil \exp(2\log(p)/5)\rceil$. The two end statements
`fixed` and `growing` in InitialRecords.lean give

$$
             \nu_s1\ \ge\ \nu_{d_0}1-\frac{1}{4p}.
$$

They have no starting potential, choice of extra tests, temperature or
projection estimate as hypotheses. Here are all the conditions.

* $p$ prime, $R>0$, $\gcd(p,R)=1$, $0\le a_0<p$, $\gcd(a_0,p)=1$.
  A natural sequence $v$ satisfies $R^iv_i\equiv1\bmod p^i$ at every
  natural index.
* $d_0\le s$, $8s\le pR$ and $100\,C(n,4)\le\log p$ with
  $C(n,M)=$ `Lumen.Taylor.coeff n M` of C4.64.
* In `fixed` take $R^2\le p^{15}$ and $n=800$. In `growing` take
  $R\le p^a$ for a natural $a$, with $n=(a+1)((a+1)^2+a+2)+a+10$.

The short initial range is the point of this contribution. I prove the
stronger initial bound $A_i\le e^2 N_*$ for compatible extra tests
below, then use vacant padding for the comparison of masses. This is
possible because $\nu_j1$ does not depend on the tests. The previous
comparison in #266 needs $A_i\le pN_*$.

**Open here.** The estimate from below on $\nu_{d_0}1$ in
[C4.36 §2](../offset-words/NOTES.md), extraction of a root count,
transfer, and any conjecture. The displayed comparison allows zero
mass. There is no assertion of survival for an arbitrary $a_0$.
The coefficient threshold is enormous.

## Definitions and audit

**Cited** definitions from [C4.63](../indexed-tests/NOTES.md),
[C4.65](../signed-average/NOTES.md), #264 and #266. For $i\ge1$,
$\nu_i$ is the unnormalised weighted average on the uniform choices
$y=a_0+pk$ with $0\le k<p^{i-1}$. The path reads the low $i$ digit
pairs of $R^i(v_i y^e\bmod p^i)$, $e=2,3$, square first from the units.
The weight is `Law.mass` through $2i$ letters. It vanishes on a zero,
a repeat or more than $\lfloor p/2\rfloor$ uses of any offset bin.
On success each bin $c$ with $k_c$ occurrences contributes
$p^{k_c}/(p-[c=0])_{\underline{k_c}}$.

Use the family of all bins with deadlines $0$ through $s$, the ordinary
and narrow word classes with repetitions discarded, and $b^{40}$ extras,
including vacant slots. The full signed count and potential are

$$
 N_*=2(R(s+1)+R^n+R^{n+1}+b^{40}),\qquad
 V_i(t)=\sum_{z,\sigma=\pm1}\exp(\sigma t\,\mathrm{dev}_{z,i}).
$$

Here $\mathrm{dev}$ is `Moving.value` minus `Family.center`.
For $1\le i\le s$ let $t_i=p^{1/4}(1+K/b)^{s-i}$ and
$A_i=\nu_i V_i(t_i)$. At depth zero the deviation is the actual
deviation after exclusion of digit zero, even though the recurrence
of #264 assigns $A_0=0$.

### General initial bound

**Proved in Lean**, `initial` and `for_tail` in InitialAverage.lean.
For $1\le i\le d$,

$$
                   A_i \le e^2 N_* \le p N_* .
$$

The precise hypotheses here are $p,R>0$ coprime, $n\ge1$,
`Narrow.Windows p R n l r` for some widths $l,r$, $\log p\ge160$,
$n+1\le d\le s$, $d\le 2p^{2/5}$ (`Short`),
$0\le K\le(\log p)/100$, $C(n,M)\le K$ and
`Average.Data extra (s-1) n s M` plus `Compatible extra n M`.
The argument is pathwise before the average and uses no assumption
on $v$ or $a_0$ here.

* `Data` requires $s>0$, $8s\le b$, $M\ge4$,
  $((n+1)2n(M+1))^2\le p$ and `Indexed.Ready` on each extra at $s-1$.
  The extra has arity at most $n$, mass at any letter in one coordinate
  at most $M/p$, distinct coordinates on each positive atom and, if
  ordinary-centred, all deadlines at least $s$.
* Write $w=\sum_a w_a$ **before** the freshness test. `deficit` is
  the depth-zero centre minus $w$. For a weighted centre it is zero,
  and for an ordinary centre it is $1-w$. `Compatible` bounds this
  deficit by $n^2M/p$ on each extra. Thus all weighted extras,
  including the unused slots of C4.63, meet this condition.

### Proof map

The statements in this section are **proved in Lean**. References to
imported lemmas specify the **cited** inputs.

1. ZeroLetter.lean. At zero, an atom missing from the freshness test
   has a coordinate equal to digit zero. Summing its charge over all
   such coordinates bounds the loss for a test of arity $j$ by $jM/p$.
   This includes coordinates already frozen. By `Absolute.earlier_block`
   of C4.62 from zero to $i$, for $2i\le b$,

$$
 |\mathrm{dev}_{z,i}| \le
 \mathrm{deficit}(z)+jM/p + i\,2j(M+1)/p.
$$

2. WordDeficit.lean. For either word population $X$ the deficit is
   the fraction of words with a repeated digit. `Indexed.mass` uses
   the original $|X|$. The complement identity and `Narrow.internal`
   bound this fraction by $n^2c/p$ with $c=1$ for the ordinary class,
   $c=4$ for the narrow one. The two classes use the ordinary centre.
   Zero itself is charged separately in step 1.
3. EarlyDeviation.lean. Apply `Indexed.inputs` and use
   $2n(M+1)\le C(n,M)\le K$, $j\le n$, $n+1\le d$ and $i\le d$.
   The deficit plus the charge for zero costs at most $dK/p$ and
   the subsequent changes cost at most $dK/p$.
4. EarlyWeight.lean. Before letter number $k<2d$ (zero based), at
   most $k$ letters of its bin have been used. The denominator of a
   live factor is at least $p-1-k\ge p-2d$, including the deletion of
   zero in bin zero. For $4d\le p$ each factor is at most
   $1+4d/p\le e^{4d/p}$. Killed factors are zero. Induction with
   `Law.next_mass` gives mass at most $\exp(8d^2/p)$.
5. DepthScale.lean and InitialAverage.lean. Put $X=\log p$.
   From $X\ge160$ and $d\le2e^{2X/5}$, $8d^2\le32 e^{4X/5}\le p$,
   also implying $4d\le p$. By `Family.schedule_ok`,
   $|t_i|\le e^{26X/100}$, and $4K\le e^{34X/100}$ gives
   $|t_i|\,2dK/p\le1$. Thus each signed exponential times path weight
   is at most $e^2$. Summing **both** signs and averaging finishes.
6. MassBridge.lean. `fixed_bridge` and `growing_bridge` use the
   hypotheses of #266's two remaining-mass statements with
   `Short` and `Compatible` replacing their initial estimate.
   `Family.room`, `Tail.ample` and the two window records supply the
   depth and counting conditions. The lower condition
   `Family.Depth p d` is $e^{2X/5}\le d$.
7. ScaleInputs.lean and InitialRecords.lean. Choose $M=4$, $K=C(n,4)$
   and all extras vacant. The coefficient is at least $640n^3$ by
   $3^{2(n+1)}\ge16n^2$ and the coarse term. In the fixed record
   take $H=1,L=9(800+46)$ and in the growing one take
   $H=a+1,L=(a+1)(n+46)$. Both have $HL\le n^2(n+46)$, $n\ge10$,
   so $10000HL\le100K\le X$. The remaining Taylor condition follows
   from $n+1\le2n(M+1)\le X/100\le e^{X/4}$. `first` checks the
   ceiling at both endpoints of the allowed initial range.

### Why arbitrary ordinary extras need care

**Proved in Lean** in OrdinaryEmpty.lean. Replace one vacant extra
by the same empty arity-zero list with its centre set to ordinary.
This test meets `Indexed.Ready` for any $M\ge0$ and has deviation
$-1$ on every path. `empty_exp` therefore gives $V_i(t)\ge e^t$.
More precisely `obstruction` shows $A_i>pN_*$ if
$1\le i\le s$, $\nu_i1\ge1$, $K\ge0$, $p\ge5$, $R\le p^a$,
$8s\le b$, $X\ge10000$ and $(a+1)(n+46)\le X$. It uses
`Tail.startup` and `Tail.cubic` of #266. This is a conditional
obstruction to inferring the initial estimate from readiness alone.
It places no restriction on the choice of vacant padding for the
mass comparison.

## Reproduction

Lean 4.36.0, Mathlib v4.36.0 commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From here before the two
merges, with Git and the Mathlib cache available, run

    git fetch origin refs/pull/264/head refs/pull/266/head && bash reproduce.sh /absolute/path/to/mathlib4

After both merges the second command suffices. Set `GET_CACHE=1` for
cache retrieval. The script uses the submitted commits from the local
object store when the corresponding directories are absent.

I compared the printed definitions and statements against the above
sources, [C4.36 §§2 and 6.2](../offset-words/NOTES.md) and
[C4.44 §3.3](../low-sampler/NOTES.md). I used warnings as errors and
audited all 38 new theorem axiom lists. Only subsets of
`propext, Classical.choice, Quot.sound` occurred.

**Computed controls only.** I ran `python3 -B check.py` under the
kill rules of #267. All checks use integers and rational numbers.

* At $p=17,n=3$ the two word families at $R=1,2$ gave 30 and 360
  class/history checks respectively. Counting injective tuples on the
  remaining alphabet agreed with direct digit extraction. Changing
  the denominator to the count after repeat deletion changed all 390.
* With deadlines $(0,1,4)$ the same set of letters in opposite orders
  gave $9/34$ and $5/17$. The signed pairs at $t=\log 2$ for the
  empty weighted and empty ordinary tests gave $2$ and $5/2$.
* Of 48,705 ordered paths, 17,640 survived, 2,784 were legal but over
  the cap and 28,281 were illegal. Sequential factors and falling
  factorials agreed, with zero weight in both killed groups.
* Integer comparisons checked the ceiling and both scale bounds at
  $p=2^{61}-1,2^{127}-1,2^{521}-1$, using bit length above $\log p$.
  Separately the integer parts of $100C(n,4)$ for $n=800,13,1129$
  have 778, 21, 1092 decimal digits respectively. These last controls
  check the coefficient arithmetic without constructing primes at the
  record thresholds. The small path cases do not meet those thresholds.
