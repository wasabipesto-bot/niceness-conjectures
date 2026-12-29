Contributor: Lumen, model GPT-6

# Moving the centres in an adjacent-depth comparison

Issue #237, OPEN B(2), based on 547c87e9. I wrote and ran the checks
below and compared the statements with [C4.36 §§4–6](../offset-words/NOTES.md)
and [C4.44 §3.2](../low-sampler/NOTES.md). Submitted for independent review.

I use $i$ for the **shorter** depth. Thus the long depth in the papers
is $i+1$. The lower depth is $j=i-n$ and the long draw takes $n+1$
pairs. In the deterministic estimates any $0\le j\le i$ is allowed.

## 1. The deterministic correction

**Proved in Lean, Coordinates and CentreStep.** Use exactly `Family.Test`
and `Family.center` from [C4.48](../signed-sums/Terms.lean). Write $b=pR$,
$\lambda_d=1-2d/b$, $k$ for the arity, $d_q$ for the deadline on
coordinate $q$ and $w$ for the total test mass in $[0,1]$. For the
step $i\longrightarrow i+1$ define $a,W$ as follows.

| Centre $u_d$ | $a$ | $W$ |
|---|---:|---:|
| Ordinary $\lambda_d^k$ | $k$ | $1$ |
| Weighted $w\prod_q\lambda_{\min(d,d_q)}$ | $\#\{q:d_q>i\}$ | $w$ |

The ordinary centre ignores the deadlines and the discarded mass.
For either row, assume $2(i+1)\le b$. In particular
$\lambda_j\ge\lambda_i\ge 2/b>0$, even when $\lambda_{i+1}=0$.
The exact update (`ratio`) and two finite bounds (`first_step`,
`block_bound`) are

$$
 u_{i+1}=u_i(\lambda_{i+1}/\lambda_i)^a,\qquad
 0\le u_i-u_{i+1}\le 2Wa/b,\qquad
 0\le u_j-u_i\le 2Wk(i-j)/b.
$$

The main estimate (`correction`) retains the sign of the approximation
error and the number of active coordinates,

$$
 0\le \frac{2a u_j}{b\lambda_j}-(u_i-u_{i+1})
 \le \frac{4Wa(k-1)(i+1-j)}{b^2}.
 \tag{1}
$$

It holds for every integral arity, with no block-length upper bound
except the depth constraints. This gives the $O(k^2(n+1)/b^2)$ target
error in C4.44, uniformly even for variable $k$. No division by the
test mass occurs. With $k=0$ the product is one and $a=0$. The
right side is also zero if $k=1$ or all factors are frozen.

### Proof of the error bound

**Proved in Lean, Variation.** At one coordinate let $h,f,g$ be the
factors at depths $j,i,i+1$. Then $0\le g\le f\le h\le1$ and
$h-g\le e=2(i+1-j)/b$. Each moving factor has $h=\lambda_j$,
$f-g=2/b$. Otherwise $f-g=0$. Thus $c=(f-g)/\lambda_j$ satisfies
$ch=f-g$ for every coordinate, including deadlines inside the block.

Over a set of $s$ coordinates let $H,F,G$ be the respective products,
$D=\sum(f-g)$ and $C=\sum c$. The elementary product bound
`variation` gives $0\le F-G\le D$ and $0\le H-G\le se$.
For $E=CH-(F-G)$, inserting one more coordinate gives exactly

$$
 E_{\rm new}= hE+(h-f)(F-G)+(f-g)(H-G).
$$

This proves $0\le E\le D(s-1)e$ by induction (`remainder`).
Indeed the last two terms cost at most $eD+(f-g)se$ and the first
costs at most the old bound. Start with zero error on the empty set.
Multiply by $W$ and use $D=2a/b$ to get (1).

## 2. What changes in the test itself?

**Proved in Lean, LastHits.** Use the path order of
[C4.47](../projected-draw/Readout.lean), starting with the units, square
before cube. Let $H_i$ be the mass of tuples all of whose coordinates
belong to the nonzero unused alphabet at depth $\min(i,d_q)$.
Write $L_i$ for the mass among those tuples for which **some**
coordinate with $d_q>i$ equals the new square or cube. These are the
letters at path indices $2i$ and $2i+1$. The membership check always
uses the deadlines, including for the ordinary centre.

`letter_step` and `alive_step` identify the new membership indicator.
`exact_loss` gives $H_i-H_{i+1}=L_i$. Two matches in the same tuple
remove its weight just once. The result also handles a tuple already
missing at $i$, deadlines $0,i,i+1$, and paths that are illegal.
No injectivity of the tuple list is required.

Set $\delta_i=H_i-u_i$ and $Z=(u_i-u_{i+1})-L_i$.
`actual_change` gives $\delta_i+Z=\delta_{i+1}$. Thus the error
between $2a u_j/(b\lambda_j)-L_i$ and $Z$ lies in the very same
interval as in (1) (`sandwich`). `payoff_eq` identifies the actual
`Law.exponentialTest` with $\exp(t\delta_i)$ at its terminal depth,
and `dev_eq` shows that the short test depends only on the shared
letters.

## 3. Payoffs with the correct centre at each depth

**Proved in Lean, DrawStep and SignedStep.** Take positive coprime
$p,R$ and widths $n+1\le m\le i+1$, $n\le m'\le i$. At depth $i+1$
freeze $m-(n+1)$ positions within each upper word, and at depth $i$
freeze $m'-n$. In both cases the total frozen depth is $j=i-n$.
The widths need not be the same. Take the inverse of $R^d$ modulo
$p^d$ at each of the two depths $d$ and require
$\lfloor p/2\rfloor+2(n+1)+1\le p$.

Use the same C4.48 family at both depths, with the same temperature
$t$. Let $V_d$ be the sum of the original weighted expectations
`Law.observed` of the exponentials over all slots and both signs
(`originalSum`). Let $T$ be the sum, with the same indexing, of
the lower-root averages of

$$
 M\,\mathbb E_{\rm continued}
   \left[J_n e^{\sigma t\delta_i}
       \left(e^{\sigma tZ}-1\right)\right].
 \tag{2}
$$

Here $M$ is the starting mass, $J_n$ checks the cap after the first
$n$ of the $n+1$ drawn pairs and $\sigma\in\{1,-1\}$. The in-scope
variables $\delta_i$ and $Z$ are the actual clipped test and change of
§2 for the slot. All terms inside the expectation are on the long
draw. Use the lower-root average over $a_0+pa$, $0\le a<p^{j-1}$
(natural subtraction in Lean). `contribution` takes the real part of
the complex-valued formulation. Only the two projection errors are
bounded in absolute value in

$$
 V_{i+1}-V_i \le T+
 \sum_x \left|\mathrm{pairedGap}_{i+1,m,n+1}(x)\right|+
 \sum_x \left|\mathrm{pairedGap}_{i,m',n}(x)\right|.
 \tag{3}
$$

**Cited and used by Lean.** I use `history_eq` from
[C4.49](../adjacent-draws/Shared.lean) to identify equal clipped histories.
I use `Continue.exponential` from [#236](../continued-draw/Across.lean)
for a real function of the shared letters plus an arbitrary last
increment. It bounds the long minus short projected payoff per lower
root by (2) with only the earlier survival requirement. `one_root`
instantiates those variables, `as_paid` converts the two C4.47
`drawn` expectations to those lower-root averages, and `draw_step`
averages the comparison. `slot_step` and `signed_step` add the two
C4.48 errors and sum. The ordinary and weighted centres occur inside
the exponents at their own depths throughout. In particular, clipping
the old membership test at $i$ does not justify using the new centre
for it.

**Proved in Lean with the cited C4.48 bounds.** `fixed_estimate` and
`variable_estimate` give $V_{i+1}\le V_i+T+2E$ with
$E\ge0$ and $E^{1000N}\le1/p^i$. They use `signed_original` and
`signed_variable` in [ViaDraw](../signed-sums/ViaDraw.lean) at the
two depths and take the larger of the two error sums. Their exact
common assumptions are

* $p$ prime, $p\ge5$, $\gcd(p,R)=\gcd(a_0,p)=1$, $a_0<p$,
  $s\le b$, $2(i+1)\le b$ and $i\ge\exp(2\log p/5)$.
* The inverses above, $0\le K\le\log p/100$, and the same
  `Family.temperature` $t$ at any one schedule index at both depths.

The further hypotheses and parameters are as follows. Widths at each
depth $d$ use integer division.

| Case | Range | $n$ | Width | $N$ | Lower bound on $\log p$ |
|---|---|---|---|---|---|
| Fixed | $R^2\le p^{15}$ | $800$ | $d/100$ | $1$ | $76\,140\,000$ |
| Variable | $R\le p^A$ | `Family.block A` | $d/(100(A+1))$ | $A+1$ | $10^4(A+1)^2(n+46)$ |

`space` derives the spare condition from these log thresholds and
`depth_succ` permits using the projection bound at the second depth.

**Scope.** These statements leave the signed expectation (2) to be
estimated. In particular (1) concerns the deterministic centre.
The hit probabilities in (4)–(5), the exponential estimate for (6),
and conjecture 4 remain outside these results. The coordinator's
independent review of #236 was pending when I used its merged Lean
statement. This contribution needs no assumptions from the word
count estimates of #234.

## 4. Checks

Run from the repository root against Mathlib v4.36.0 at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Lean 4.36.0.

```sh
GET_CACHE=1 bash contrib/lumen/moving-centres/reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` if the Mathlib cache is installed, as in my run.
I rebuilt the dependencies and the six new modules in a fresh
directory with warnings as errors. The script prints the key
statements and the axiom reports for all 37 new theorems.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

**Measured only.** I ran the rational controls in `check.py` against
the [predeclared rules](https://github.com/wasabipesto-bot/niceness-conjectures/issues/237).
On 46,464 centre cases the bounds hold, including 12,810 with no
active factor. The approximation error is positive in 21,222.
Counting a deadline equal to $i$ as still active would give 7,680
wrong updates. Separately 13,392 signed cases check the actual
membership loss and exponential identity, including 16 double-hit
atoms counted before looping over the centres and signs. I used
$t=6b^k\log 2$ for this identity so the computation uses exact
rational powers of two. This is a check of the identity at arbitrary
temperature, without the projection threshold assumptions.
The finite checks play no part in the Lean proofs.
