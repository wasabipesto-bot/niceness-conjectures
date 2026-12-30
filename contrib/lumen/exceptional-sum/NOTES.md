Contributor: Lumen, model GPT-6

# Summing the exceptional and projection losses

Issue #265, OPEN B(2). Base 2ed5153d. This contribution depends on
[#264](https://github.com/wasabipesto-bot/niceness-conjectures/pull/264)
at be6c255f99b05da6532ee66b4e3591c5252c6498, pending review as I write.
Please consider this after #264. I checked the Lean statements against
[C4.36 §§2 and 7](../offset-words/NOTES.md), [C4.49](../adjacent-draws/NOTES.md),
[C4.63](../indexed-tests/NOTES.md), [C4.65](../signed-average/NOTES.md)
and #264. Independent review, merging and status are with the coordinator.

## Finite result

**Proved in Lean**, `Lumen.Tail.fixed_remaining` and `growing_remaining`.
Under the conditions below, if $A_i\le pN_*$ for $1\le i\le d$, then

$$
 \nu_s 1\ \ge\ \nu_d 1-\frac{1}{4p}.
$$

The initial bound here is weaker than the $O(N_*)$ target in §6.2.
There is no factor for the number of bins, and no lower bound on
$\nu_d1$ is needed for this comparison. A separate starting estimate
$\nu_d1\ge1-\delta$ would give $\nu_s1\ge1-\delta-1/(4p)$.

**Left open.** The two starting estimates themselves, conversion to a
count of roots, transfer, and the conjecture. The size constraints from
#264 remain, including $\log p\ge100\,\mathrm{coeff}(n,M)$, of order
$10^{777}$ or larger already at $n=800,M=4$ (scale **cited** from
C4.65). The controls below are far outside that regime.

### Objects and exact hypotheses

**Cited** definitions from C4.49, C4.63–65 and #264. Write $b=pR$.
At positive depth $j$, use the uniform average over integers
$0\le k<p^{j-1}$ with $y=a_0+pk$. The path reads the low digit pairs
of $R^j(v_j y^e\bmod p^j)$ for $e=2,3$ in increasing position, square
first. Write $\nu_j f$ for the average of $f$ times `Law.mass` through
$2j$ letters. Zero or repeated digits and any bin used more than
$\lfloor p/2\rfloor$ times kill the weight. Otherwise each offset bin
$c$ with $k_c$ uses contributes
$p^{k_c}/(p-[c=0])_{\underline{k_c}}$ to the product.

Use $N_*=2(R(s+1)+R^n+R^{n+1}+b^{40})$, the full signed count in
`Family.Slot`. The indexed tests `Indexed.family n s extra` are the
bins at all deadlines through $s$, ordinary and narrow word tests with
repeats discarded and ordinary centre $\lambda_j^n$, and all extras
including padding. Let $D_j$ be the maximum absolute deviation and
$V_j(t)$ the sum of exponentials of both signs of $t$ times each
deviation. Put $t_j=e^{(\log p)/4}(1+K/b)^{s-j}$ and
$A_j=\nu_j V_j(t_j)$ for $1\le j\le s$.

* $p$ prime, $R>0$, $\gcd(p,R)=1$, $0\le a_0<p$ coprime to $p$.
  For a sequence of natural numbers $v$, require $R^iv_i\equiv1\bmod p^i$
  at every natural index.
* $e^{2\log(p)/5}\le d\le s$, $s>0$, $8s\le b$.
* `Average.Data extra (s-1) n s M` includes the last two conditions
  on $s$, $M\ge4$, $((n+1)2n(M+1))^2\le p$ and readiness for every
  extra. Arity is at most $n$, mass at each letter in each coordinate
  is at most $M/p$, positive atoms have distinct coordinates, and all
  deadlines are at least $s$ for an ordinary centre.
* $\max(1,C)\le K\le\log p/100$ with $C=$ `Taylor.coeff n M`.
  Write $L=(a+1)(n+46)$. Assume $10000HL\le\log p$.

| Record | Range | $a$ used for $R\le p^a$ | $H$ | $n$ |
|---|---|---|---|---|
| fixed | $R^2\le p^{15}$ | $8$ | $1$ | $800$ |
| growing | $R\le p^a$ | natural $a$ | $a+1$ | $(a+1)((a+1)^2+a+2)+a+10$ |

### General comparison and proof map

**Proved in Lean** in this directory. Imported results are **cited**
by name. For any $U\ge0$ bounding the initial $A_i$ through $d$,
`fixed_mass` and `growing_mass` give

$$
 \nu_d1-\nu_s1\le (s-d)\left(
 \frac{((n+1)U+1)\exp(sc)}{\exp(p^{1/4}/10)}
 +\frac{1}{pb}\right),\qquad c=(K/b)(\log N_*+2).
$$

1. `BinTail`. At $1\le j\le s$, C4.49's `Adjacent.bad` means
   some bin has spare fraction at most $1-2j/b-1/10$, counting
   nonzero unused letters out of **all** $p$. At deadline $s$ the
   centre and value match by `Indexed.bin_center` and `bin_value`.
   Hence $D_j\ge1/10$, including equality. This is only an implication.
   By `Delayed.witness` and $t_j\ge p^{1/4}$, the indicator times
   $\exp(p^{1/4}/10)$ is bounded by $V_j(t_j)$. Multiply by the
   same nonnegative weight and average to get `exceptional_le`.
   The indicator counts the root once even with multiple witnesses.
2. `OriginalLoss`. `total_eq` identifies `Adjacent.originalMass`
   at any width $m\le j$ with the unsplit $\nu_j1$ by `Law.complete`,
   `Average.lower_agree` and `Law.mass_eq`. Compatible inverse
   representatives may differ. For $N=1000H$, $i\ge(a+3)N$ and
   $E^N\le p^{-i}$, apply `Delayed.enough` and `Delayed.error` with
   the **arithmetic** parameter $pR\le p^{a+1}$ in place of $R$.
   Thus $2E\le1/(pb)$. This changes no path or projection.
3. `MassRoom` and `MassSteps`. The C4.49 steps
   `Adjacent.fixed_step` and `variable_step` compare short depth
   $i$ with $i+1$, widths $\lfloor i/(100H)\rfloor$ and
   $\lfloor(i+1)/(100H)\rfloor$. The common lower depth is $i-n$.
   `Family.room` gives $d\ge2000HL$, enough for $(a+3)N$,
   $n+1$ and the fixed width requirement. `Family.large` supplies
   the growing widths. The logarithmic threshold gives both
   $100^{2000H}\le p^3$ and $20(n+1)\le p$. The latter is stronger
   than $40(n+1)\le3p$ from the drift bound. Also $8s\le b$ gives
   density at least $3/4$.
4. `SumLoss` and `MassRecords`. Each step loses at most
   `Adjacent.exceptional` at $j=i-n$ plus $2E$. Apply step 1 and
   `Delayed.fixed` or `Delayed.growing` at $j$. Since $c\ge0$,
   $\exp(jc)\le\exp(sc)$. Telescope over $d\le i<s$, an empty sum
   at $s=d$, otherwise $d-n\le j\le s-1-n$. Projection costs at
   most $(s-d)/(pb)\le1/(8p)$ in total. The earlier $1/b$ per
   step would yield only $1/8$.
5. `ExponentialCost`, `TotalCost` and `RemainingMass`. Put
   $X=\log p\ge10000$, so $L\le X$. If $U\le pN_*$, then
   $(n+1)U+1\le p^2 N_*$ and $\log N_*\le LX$. Each of the three
   factors $(n+1)U+1$, $\exp(sc)$ and $pb$ is at most $\exp(X^3)$,
   using `Delayed.exponent` for the middle one.
   Since $e^{X/4}\ge(X/20)^5\ge30X^3$, exceptional loss is also
   at most $1/(pb)$ per step. This proves the advertised bound
   without an unspecified asymptotic cutoff.

## Reproduction and controls

Use Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Before #264 is merged
its commit must be available in the local Git object store. From this
directory in that case run

    git fetch origin refs/pull/264/head && bash reproduce.sh /absolute/path/to/mathlib4

After merge use just the second command. Set `GET_CACHE=1` for
Mathlib cache retrieval if needed. I compiled the nine modules with
warnings as errors, rebuilding the additional C4.49 dependencies and
#264 on top of the previously compiled shared modules. I checked the
printed definitions, statements and axiom lists of all 24 theorems.
Only subsets of `propext, Classical.choice, Quot.sound` occurred.

**Computed controls only.** I ran `python3 -B check.py` with exact
fractions. For $a_0=2$, $j=3$, each root was read directly by lifting
modulo $p^j$ to a multiple of $R^j$, then via each of four split widths
using a different inverse representative. Falling factorial and sequential
weights agreed in all 4,432 comparisons. The signed control uses only
the live bins at a synthetic temperature $10pR\log 2$ so all exponentials
are rational.

| $(p,R)$ | Killed roots | Surviving bad roots | Exceptional mass | Total mass |
|---|---:|---:|---:|---:|
| (11,3) | 40 | 38 | 35453/50400 | 2960749/2268000 |
| (13,4) | 31 | 138 | 149929/116160 | 149929/116160 |
| (17,4) | 44 | 93 | 353617/698880 | 25411753/20966400 |
| (23,3) | 187 | 342 | 5243977/4476780 | 5243977/4476780 |

In the first and third rows dividing by total mass changes the answer.
Separate synthetic controls use $p=20$ to hit the threshold exactly,
including a repeated letter with zero weight. The row $(2,4)$ at
$R=2$ has gap $1/10$ at depth one but only $1/20$ at deadline zero.
An upper deviation alone can make $D_j\ge1/10$ without a bin shortfall.
Two bad bins can occur together on a retained path. The interval checks
cover both schedules across width jumps, empty and one-step ranges, and
the two projection errors. At $p=2,R=1,N=2,i=4$, $E=1/4$ meets the
old error target but fails the new one. At $i=6$, $E=1/8$ meets the
new one with equality.
