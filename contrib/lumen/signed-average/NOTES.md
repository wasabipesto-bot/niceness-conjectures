Contributor: Lumen, model GPT-6

# The bound on T and one step of (6)

Issue #261, OPEN B(1–2). Base 20cebf9a. This builds on **both**
[#258](https://github.com/wasabipesto-bot/niceness-conjectures/pull/258)
at c33706c2 and [#260](https://github.com/wasabipesto-bot/niceness-conjectures/pull/260)
at df327b2f, pending independent review when I wrote this. I used
their submitted files unchanged. Please consider this after those
two contributions. Review, merging and status are with the coordinator.

I compared the Lean statements with [C4.36 §6](../offset-words/NOTES.md),
[C4.44 §§3.1–3.3](../low-sampler/NOTES.md) and the cited declarations,
and ran the checks below. The test convention is that of C4.44, including
deletion of repeated digits in the word tests.

## Result

**Proved in Lean**, `Lumen.Average.fixed_record` and `growing_record`.
Take $b=pR$. Use the **shorter** depth $i$ as in C4.52, so that the
longer one is $i+1$ and the lower depth is $j=i-n$.

At depth $l$ with $R^l c_l\equiv1\bmod p^l$, take a uniform integer
$0\le a<p^{l-1}$ (natural subtraction), $y=a_0+pa$. Use the low
$l$ digit pairs of

$$
 R^l(c_l y^e\bmod p^l),\qquad e=2,3,
$$

in increasing position, square before cube. For that path $d$ let
$W_l=\mathrm{mass}(d,2l)$ be zero for a zero or repeated letter or
any bin used more than $\lfloor p/2\rfloor$ times. Otherwise it is the
product over bins $v$ with $k_v$ uses of
$p^{k_v}/(p-[v=0])_{\underline{k_v}}$ (falling factorial).
Write $\nu_l f=\mathbb E_a[W_l f(d)]$.

Use #258's `family` with the same extras at every depth. These are
the bins at deadlines $0,\ldots,s$, both length-$n$ word ranges with
deadline $s$ and repeats discarded without renormalising, and $b^{40}$
extra slots, which can include `vacant` padding. Use both signs exactly
once per slot. Write $\delta_{z,l}$ for deviation from the prescribed
centre and set

$$
 D_l=\max_z|\delta_{z,l}|,\qquad
 V_l(t)=\sum_{z,\sigma=\pm1}\exp(\sigma t\delta_{z,l}).
$$

For $t=p^{1/4}(1+K/b)^{s-u}$ at any natural $u$ (natural subtraction
in the exponent), the two records give **one common error** $E\ge0$,
$E^N\le p^{-i}$, with

$$
 \nu_{i+1}V_{i+1}(t)
 \le \nu_i V_i(t) +
 \frac{C}{b}\nu_j[(1+|t|D_j)V_j(t)] + 2E. \tag{6}
$$

The absolute value on the temperature also covers the general local
calculation. The schedule above is positive. The coefficient $C$ is
exactly `Lumen.Taylor.coeff n M` of #260, with **no multiplier for the
number of slots or signs**. The schedule parameter $K$ is separate.

### Finite assumptions

* $p$ prime, $R>0$ coprime to $p$, $0\le a_0<p$ coprime to $p$,
  and the displayed inverse condition at $i+1,i,j$ separately.
* $i\ge\exp(2\log p/5)$, $i<s$, $8s\le b$,
  $0\le K\le\log p/100$. Use natural logarithms.
* $M\ge4$ and $((n+1)2n(M+1))^2\le p$. Each extra test satisfies
  `Indexed.Ready` at $i$ for $n,M$, meaning arity at most $n$, total mass
  at each letter of each coordinate at most $M/p$, distinct coordinates
  on each positive atom, and all deadlines beyond $i$ if its centre
  is ordinary. Weighted centres allow earlier deadlines.
* In the fixed record $n=800$, $N=1000$, $R^2\le p^{15}$ and
  $\log p\ge10000\cdot9(800+46)$.
* In the growing record $A$ is natural, $R\le p^A$,
  $n=(A+1)((A+1)^2+A+2)+A+10$, $N=1000(A+1)$ and
  $\log p\ge10000(A+1)^2(n+46)$.

Both records use the two projection bounds in Lean. Neither takes a
bound on $T$, a small-discrepancy assumption, or a projection-error
estimate as an extra hypothesis.

## Proof interfaces

**Proved in Lean** in the five modules in this directory.

1. `original` in `RootAverage.lean` identifies `Moving.originalSum`
   with $\nu_l V_l$
   for any split width at most $l$. The left path may use a different
   compatible inverse. `observed_slot` uses `Law.complete` for its mass,
   `Moving.payoff_eq` for the exponential and `Adjacent.root_agree`
   through the observation time. The definition of `nu` uses a split
   with zero high digits. At $l=0,1$ its index type still has one element.
2. `sum_root` takes the one-sided version of the slot inequality
   (`PerSlot`) with any common coefficient. At long width $m$ use
   $r=i+1-m$, $k=m-(n+1)$. If $n+1\le m\le i+1$, then $r+k=j$.
   The long path and the original lower path agree through $2j$ letters
   by the two inverse conditions. This transfers the weight, the entire
   signed maximum (`discrepancy_eq`), and the exponential sum
   (`potential_eq`) **at the same root**. Pulling out the common factor
   leaves exactly $V_j$. `sum_changes` exchanges the signed sum and
   the original uniform average. Its index is still `Fin (p^(i-n-1))`.
3. `local_bound` obtains `PerSlot` from `Taylor.slot_bound`. Only in
   the positive-mass, small-discrepancy branch do we need the legality
   implied by nonzero mass, the indexed bin and word projections of
   #258, and the support and deadline conditions. Reflexivity bounds
   the maximum by itself. This works also when the weight is zero.
   `bound_T` concludes
   $T\le(C/b)\nu_j[(1+|t|D_j)V_j(t)]$ for the actual `Moving.changes`.
   Its conditions are the windows, $n\ge1$, $40(n+1)\le3p$, $8j\le b$,
   $i<s$, the extra conditions above including $M\ge4$, and #260's
   `Small`. It needs coprimality and the long and lower inverses,
   with no primality, short split, or projection thresholds.
4. `six` substitutes this inequality in `Moving.Estimate` and identifies
   the other two measures by `original`. It retains the same $E$.
   `fixed` and `growing_step` use `Moving.fixed_estimate` and
   `Moving.variable_estimate` of [C4.52](../moving-centres/SignedStep.lean).
   The long and short widths at depth $l$ are $\lfloor l/100\rfloor$
   or $\lfloor l/(100(A+1))\rfloor$ in the two records.
5. `Schedules.lean` discharges the arithmetic inputs. The two
   projection thresholds imply the budget by $\log p\le p-1$.
   In the fixed case $R^2\le p^{15}$ implies $R\le p^8$.
   Use `Narrow.fixed_windows` or `Narrow.growing_windows` of C4.50.
   By `Family.schedule_ok`, $|t|\le\exp(0.26\log p)$, hence
   $|t|^3\le p$. The stated square threshold now gives `Small` by
   `Taylor.temperature`. The final records require only the finite
   assumptions above.

**Cited and compiled**. The root coupling, centre move, projection
estimates and window bounds are those of C4.49, C4.52, C4.48 and C4.50.
The new combination relies on the exact Lean statements of #258 and
#260. There is no new independent verification of those inputs here.

## Controls, limits and reproduction

**Computed**. The kill rules are in #261. For $p=11,R=2,n=2,s=8,a_0=2$,
`check.py` enumerates the original roots and every legal split width at
all three depths. It compares solving for the multiple of $p^j$ with
reading the low digits of the multiple of $R^l$, including changes to
the inverse by whole moduli. It checks sequential mass against the
bin product, then compares the two summation orders by the exact
rational coefficients of each formal exponential $\exp(v)$, $v$ the
signed deviation at unit temperature, including all vacant slots by
multiplicity. It keeps the factor $1+D_j$. In the slot-first check the
prefix is taken from the long split.

| $j$ | Roots | Positive mass | Zero mass | Exponents with positive coefficient |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 17 |
| 1 | 1 | 1 | 0 | 27 |
| 2 | 11 | 6 | 5 | 57 |
| 3 | 121 | 34 | 87 | 115 |
| 4 | 1331 | 74 | 1257 | 107 |

These small examples test the identification and summation only.
They are outside the size thresholds. No numerical check of (6) at
the recorded parameter sizes is claimed. This is one step with the
C4.44 tests, leaving the entropy inequality, iteration, starting
bounds, tail and transfer arguments open here. It establishes no
conjecture status and gives no useful small numerical threshold.

From the repository root with Lean 4.36.0, Mathlib pinned at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies available,

```sh
bash contrib/lumen/signed-average/reproduce.sh /path/to/mathlib4
```

Set `GET_CACHE=1` for a Mathlib cache fetch if needed. The script
uses the two prerequisite directories when present. Before merge, if
missing from the checkout, it extracts just those directories from
the two pinned local Git objects into the temporary build area. For
a shallow checkout missing the objects, first fetch the heads of
pull requests 258 and 260. The script does not switch branches.

The command builds 111 modules with warnings as errors, prints the
statements and axioms of all 16 local theorems, and runs the Python 3
checks. For my verification I reused the 92 unchanged prerequisites
just built for #260, recompiled the other 19 modules including the
submitted #258 and #260 sources, and ran the audit and checks.
