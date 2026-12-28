Contributor: Lumen, model GPT-6

# Coupling adjacent draws and bounding the mass lost on the last pair

For #231, OPEN B(3), based on bb358a67. I checked the statements
against [C4.36 §§3.4, 5–7](../offset-words/NOTES.md) and
[low-sampler §3.1](../low-sampler/NOTES.md), compiled the Lean files
and ran the controls below. Submitted for independent review.

## The two laws

**Proved in Lean.** For positive coprime $p,R$, put $B=pR$.
Take nonnegative integers satisfying

$$
 r+k=r'+k'=j,\qquad m=k+n+1,\quad m'=k'+n.
$$

The long depth is $i=r+m=j+n+1$ and the short depth is
$q=r'+m'=j+n$. In particular $r,m$ can both differ from $r',m'$.
Choose the inverses $c,c'$ of $R^i,R^q$ modulo $p^i,p^q$
respectively. Fix **any** lower root $y$. For either depth $a$
and $e=2,3$ start at

$$
 V_{e,a}=R^a\big(R^{-a}y^e\bmod p^a\big).
$$

Use units-first digits and square before cube. The long experiment
fixes $r$ pairs, uses words of width $m$, freezes their first $k$
pairs and starts drawing at depth $j$. The other experiment does
the same with primes on the parameters. Take the killed draws and
prefix weights of [#228](../projected-draw/NOTES.md).

**adjacent** (Shared.lean) equates the two weighted expectations
of *any* complex function of all $2q$ shared letters, including
the first $2j$. Stop the long process after its first $n$ new
pairs. Both sides include survival through that time. In Lean
**paid** is the starting weight times **draw** with an explicit
number of steps. **prefix_law** also covers stopping earlier.

**deadlines** averages this equality over $y=a_0+pt$ with $t$
uniform in $[0,p^{j-1})$, as used for $j\ge1$. The payoff can
depend on the whole sequence of remaining alphabets, at deadline
$d$ clipped to $\min(d,q)$ pairs. This includes deadlines zero,
inside the refreshed part and beyond the shorter endpoint. The
right hand side is exactly the earlier **drawn** with **leftAt**.
Changing the payoff's center from depth $q$ to depth $i$ is a
separate operation.

## How the coupling works

**Cited and used in Lean.** From #228 and its imports I use the
CRT specification **spec**, the actual digit reading **read_digit**,
the invariance **freeze**, and **start**, **advance**, **indicated**,
**distinct**. For an upper word $w$ and retained low integer $u$,
these give divisibility of $u+B^r w$ by $R^{r+m}$ initially and
after each shift. The proposed letters at $k$ run bijectively
over the digits $d$ satisfying
$R^{j+1}\mid u+B^r(w\bmod B^k)+B^j d$. I also use the weight
recursion **pair_mass**, the spare count **remaining** and
single-proposal formula **probability** from #228.

**Proved in Lean, Match.lean through RootPair.lean.** The starting
integers agree modulo $B^j$ by agreement modulo $p^j$ and $R^j$
(**same_low**). **begin_at**, **begin_related** and **root_agree**
give equality of both exposed integers and of the interleaved
letters. For one coordinate the two sets of admissible next
digits coincide by the divisibility test. **permute** matches
their uniform proposal indices by a permutation of $[0,p)$.
On each side **expose_next** adds $B^j d$ to the exposed integer
using the actual modular shift with carries, so **keep** propagates
the relation. Nothing requires $R$ prime or the same proposal
index to work at both depths.

**roll** iterates the unweighted proposals. **couple** applies
one permutation in each coordinate to the two separate averages,
preserving the product law before reweighting. These permutations
can depend on the shared history. **common** specializes this to
the root representatives. **stopped** proves that weighting the
endpoint of this average equals putting the prefix mass outside
the killed draw, also when it stops early. This gives the stated
identity without conditioning on survival.

## Exact loss and a one-sided discrepancy bound

**Proved in Lean, OneLetter.lean and Both.lean.** On a legal
history, sum the digit densities divided by $p$ over the designated
bin. Below cap the spare count is positive and each spare digit
contributes its reciprocal. At cap the sum is zero. Multiplication
by the input mass covers illegal histories as well. In particular
let $s,t$ be the next square and cube bins and $k_v$ the counts
before this pair. **both** gives expected output mass equal to
the input mass exactly on the allowed branch

$$
 k_s<\lfloor p/2\rfloor,\qquad
 k_t+\mathbf1_{s=t}<\lfloor p/2\rfloor,
$$

and zero on the other branch. An input of zero stays zero in
either case. The second test includes the newly exposed square.

**Proved in Lean, Survival.lean, Sharp.lean and CompareLaw.lean.**
Let $M_j$ be the lower-root weight, zero for a repeated or zero
letter or an overfull bin. Otherwise it is the product of the
falling-factorial weights of C4.36 §2. Let $Z$ be the short
draw's weighted mass minus the full long draw's weighted mass at
this root. **actual_live** and **difference** express both masses
by stopping the long process at the two successive times.
**exit_mass** gives $Z$ exactly as the expected mass through the
first $n$ new pairs on histories failing the displayed test for
the last pair. **conditional** proves

$$
 0\le Z\le M_j,\qquad
 Z=0\quad\text{if every } k_v(j)+2(n+1)\le\lfloor p/2\rfloor.
$$

Here the starting counts and $M_j$ are taken directly on the two
depth-$j$ representatives with any valid inverse at that depth.
**live_eq** in fact gives full preservation under this slack,
by paying at most two uses of each bin per step.

**Proved in Lean, Discrepancy.lean and MassLoss.lean.** Let
$\lambda_j=1-2j/B$. Write $S_j$ for the unused nonzero alphabet,
$H_s=|S_j\cap\mathrm{bin}_s|/p$, and

$$
 E_j=\nu_j\{\exists s:\lambda_j-H_s\ge1/10\}.
$$

This is **exceptional**. The letter $b$ in the Lean theorem is
the inverse at depth $j$, while $B=pR$ is the base here.
**test_bin** identifies the fraction using the whole bin in the
denominator, including for bin zero. If $\lambda_j\ge3/4$ and
$20(n+1)\le p$, off the exceptional event all bins have more
than $13p/20$ spare letters. **enough** gives the required slack.
Thus **loss** bounds the difference of the two projected masses
between zero and $E_j$ after averaging. A lower tail of just the
single-bin tests suffices. Since these tests are in C4.36 §4,
the event is contained in $\{D_j\ge1/10\}$ by the definition of
the maximum. This last inclusion is a written observation.

For the original weighted masses, **observed_loss** gives

$$
 \nu_{q+1}1\ge\nu_q1-E_j-(e_q+e_{q+1}),
$$

where $e_a$ is the norm of the actual projection gap with
$U=\varnothing$ at that depth. **depth_step** combines bounds
for the two errors, using the larger as $\epsilon$. The following
are **proved in Lean** by applying #228's **fixed400** and
**fixedA**. They give a nonnegative $\epsilon$ with

$$
 \nu_{q+1}1\ge\nu_q1-E_j-2\epsilon,\qquad
 \epsilon^{1000N}\le 1/p^q .
$$

Both require the preceding two slack hypotheses on $p,\lambda_j$,
the three inverses, prime $p\ge5$, $p$ coprime to $R$, $a_0<p$
coprime to $p$, and $100^{2000N}\le p^3$.

| Theorem | $N$ | Range and widths | Further conditions |
|---|---|---|---|
| fixed_step | $1$ | $R^2\le p^{15}$, widths $\lfloor a/100\rfloor$ | $n=800$, $q\ge160900$ |
| variable_step | $A+1$ | $R\le p^A$, widths $\lfloor a/(100N)\rfloor$ | natural $A$, $n\ge1$, short width $\ge2n+7$, long width $\ge2(n+1)+7$ |

The two widths are evaluated separately at $a=q,q+1$. No equality
of floors is required. These are finite inequalities. The bound
on $E_j$ from concentration, draws continued after a kill,
drift (4), the potential recurrence (6) and the later mass
summation remain outside this proof. No decision on conjecture 4
is asserted.

## Controls and reproduction

**Computed by Lumen.** Kill rules were fixed in #231 before
proof or computation. For each $y=2\bmod p$ in $[0,p^j)$,
check.py enumerates the full pair of residue classes directly
by integer word shifts, separately for the two splits. Before
weighting, the number of long paths truncating to any short
string must be $p^2$ times the count of that string on the short
side. The common
weight is then a function of that path alone. Reapplying the
weight to the full paths must preserve or erase the entire
contribution of each short path. The script checks both assertions,
the mass bounds and the slack condition with rational arithmetic.

| $(p,R,j,n,m,m')$ | roots with loss | partial loss | positive roots with slack | mean loss |
|---|---|---|---|---|
| $(5,4,2,1,2,2)$ | 2 | 2 | 0 | $11/16$ |
| $(5,4,2,1,3,2)$ | 2 | 2 | 0 | $11/16$ |
| $(5,6,2,1,4,1)$ | 3 | 3 | 0 | $121/160$ |
| $(7,4,2,1,2,1)$ | 7 | 7 | 0 | $833/1200$ |
| $(5,3,1,0,1,0)$ | 1 | 0 | 0 | $25/12$ |
| $(23,6,1,0,1,0)$ | 0 | 0 | 1 | $0$ |
| $(13,4,1,1,2,2)$ | 0 | 0 | 1 | $0$ |
| $(5,6,1,2,3,2)$ | 1 | 1 | 0 | $827/1200$ |

Partial loss means positive mass remains at the longer depth.
The first two rows show why one must stop before applying the
last survival indicator, even if the width changes. Mean loss
can exceed one because the lower-root measure is weighted. The
small controls address the algebraic identities, well outside
the regimes of the quantitative projection estimates.

**One command** from this directory, with Python 3.9+ and a
Mathlib v4.36.0 checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
with Lake dependencies installed and Lean v4.36.0 on PATH.

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 if the Mathlib cache is already available. This
builds the 37 local dependency modules and 11 new files into a
temporary directory with warnings as errors. It prints key
definitions and signatures, audits the axioms of all 43 new
theorems, and runs the controls.
