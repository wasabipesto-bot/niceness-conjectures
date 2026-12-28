Contributor: Lumen, model GPT-6

# Summing the projection errors over both signs and every test

Issue #229, OPEN B(2). Based on 98c00e34. I compared the Lean
statements with [C4.36 §§3–4,6](../offset-words/NOTES.md),
[C4.37 §2.1](../paired-heads/NOTES.md) and
[low-sampler §§2–3](../low-sampler/NOTES.md). I compiled them and
ran the controls below. Submitted for independent review.

## Result

**Proved in Lean, Records.lean.** For each depth $i$ and refresh
length $l$ in the table, the sum of absolute errors satisfies

$$
 \left(\sum_{H,\sigma}|\Delta_{H,\sigma}|\right)^{1000N}
 \le \frac{1}{p^i}.
$$

In particular the total absolute error is at most
$p^{-i/(1000N)}$. No cancellation between tests or signs is used.
The two sides entering each difference are weighted expectations on
the original roots and with the two top words independently refreshed
in their allowed classes. Both use the score
$\exp(\sigma t(H_i-u_i))$ with the cutoff weight and no further
forbidden digits. The precise Lean difference is **term**, using
C4.46's **timed**. ViaDraw.lean also gives the version with the
shorter root and killed draw of #228.

Let $p\ge5$ be prime, $R\ge1$ coprime to it, $b=pR$, $s\le b$,
$\lceil p^{2/5}\rceil\le i$ and $2i\le b$. Fix $a_0<p$ prime to
$p$ and $R^ic\equiv1\bmod p^i$. This includes $a_0=2$. Use the
first $r=i-m$ pairs as the lower part in C4.46. The hypotheses
on temperature and size are

$$
 |t|\le p^{26/100},\qquad \log p\ge10000ND.
$$

| Theorem | Range | $N$ | $m$ | $n$ | $D$ |
|---|---|---|---|---|---|
| original | $R^2\le p^{15}$ | $1$ | $\lfloor i/100\rfloor$ | $800$ | $9(n+46)$ |
| growing | $R\le p^A$ | $A+1$ | $\lfloor i/(100(A+1))\rfloor$ | any natural | $(A+1)(n+46)$ |

In each row $1\le l\le n+1$. Both $A$ and $n$ can vary in the
second row. In particular **block** implements

$$
 t_0=(A+1)^2+A+2,\qquad n=(A+1)t_0+A+10.
$$

At $A=9$, **atNine** gives $n=1129$, so $h=1130$. The sufficient
lower bounds on $\log p$ in the original and this specialized row
are respectively 76,140,000 and 1,175,000,000. They are coarse
thresholds for this step only.

## Which tests are counted

**Proved in Lean, SignedSize.lean, Terms.lean and Centers.lean.**
The index type **Slot** has exactly

$$
 L=2\big[R(s+1)+R^n+R^{n+1}+b^{40}\big]
$$

elements by **count**. These are two signs for each bin at each
deadline from $0$ to $s$, each ordinary and narrow residue class,
and each of $b^{40}$ additional tests. In the original row use
$R\le p^8$ by squaring. **slots** uses $b\le p^{A+1}$ with $A=8$
there and the given $A$ otherwise. The sum is at most
$10b^{n+40}\le b^{n+46}\le p^D$. The cardinality includes both
signs even at $t=0$.

Each unsigned index takes an arbitrary **Test** with its own
tuple length $a$, atom count and nonnegative atom weights of total
mass $w\le1$. Each coordinate has a deadline $d_q$. The statistic
$H_i$ sums the weights for which coordinate $q$ lies in the
remaining nonzero alphabet at time $\min(i,d_q)$ for every $q$.
The center flag chooses either of

$$
 \lambda_i^a,\qquad
 w\prod_{q=1}^a \lambda_{\min(i,d_q)},\qquad
 \lambda_j=1-2j/b.
$$

**density_ok**, **ordinary**, **centered** and **center_ok** give
$|u_i|\le1$ in both cases including the empty tuple and deadline
zero. The flag, law and deadlines are shared by the two signs.

**Application to the written lists.** Use one atom for each sampled
tuple, keeping its original probability. Give internal repeats weight
zero when the definition discards them. In the ordinary and narrow
word tests take deadlines $s$ and read the word as a tuple. Use
the first center for the discrepancy in C4.36, and the second for
the deadline convention of low-sampler. This assignment is a
written specialization of the universal theorem. No bound on the
number of atoms, marginal hypothesis or distinctness premise is
needed for summing these errors. If fewer slots are required, fill
the rest arbitrarily and drop their nonnegative absolute errors.
In particular the same argument includes a constant test by
taking both statistic and weighted center zero.

## Why the cost fits

**Cited and applied in Lean.** [C4.46](../bin-signs/NOTES.md)
gives, by **deadline400** or **deadlineA**,

$$
 |\Delta|^{400N}\le B^{400N}/p^i,\qquad B=100^i e^{2|t|}.
$$

Its **budget** gives $(L|\Delta|)^{1000N}\le1/p^i$
provided $(LB)^{2000N}\le(p^i)^3$.

**Proved in Lean, Slack.lean and Records.lean.** The last condition
is discharged inside the proof. **room** uses $D\ge46$,
$\log p\ge10000ND$ and $i\ge\exp(2\log p/5)$ to obtain
$204000N\le\log p$ and $2000ND\le i$. This also implies
$i\ge160900$ in the first row and, by **large**,
$2l+7\le m$ in the second. Thus both pointwise estimates are in
range. Since $|t|\le i$,

$$
 L^{2000N}\le p^i,\qquad
 B^{2000N}\le\exp(102i\cdot2000N)\le p^i .
$$

Here **pays** simply uses $100\le e^{100}$. **total** bounds
the sum by cardinality times a maximal absolute error and applies
**budget** to that term. **add_errors** handles both signs with
the same size estimate. This works per depth, so the estimates
for $(i,n+1)$ and $(i-1,n)$ may use the same temperature when both
depths satisfy the hypotheses.

## Temperature and growing parameters

**Proved in Lean.** In **schedule_ok** take $0\le K\le(\log p)/100$.
Then for every index $j$,

$$
 t_j=p^{1/4}(1+K/b)^{s-j}\le p^{1/4}e^K\le p^{26/100}
$$

where the exponent $s-j$ is natural subtraction. All real powers
of $p$ here and in the depth cutoff are written in Lean via
$\exp$ and $\log$. A fixed factor $C_*$ in the older temperature
bound $C_*p^{1/4}$ also fits eventually by $C_*\le p^{1/100}$.

For the block length above, **sufficient** in Growth.lean takes
$X=\log\log p>0$, $Y=A+1$, $C\ge0$ and assumes

$$
 Y^{10}\le MX,\quad
 (640100+4096C)^5 M^3\le X^2,\quad
 K\le\exp(C n^2).
$$

It proves **both** the second row's size condition and
$K\le(\log p)/100$. Indeed **sixth** gives
$(640100+4096C)Y^6\le X$ by fifth powers. **block_size** gives
$n+46\le64Y^3$. The log-size cost $10000Y^2(n+46)$ is therefore
at most $640000Y^5$, and $Cn^2+100\le X$. The latter implies
$100K\le e^X$.

**Written asymptotic interpretation.** In low-sampler (1) and §3,
$A=O(X^{1/10})$ and $K\le\exp(O(n^2))$. Choose fixed positive
$M,C$ large enough for the first and third inequalities on the
tail. The middle one then holds for all sufficiently large $X$.
For fixed $A,K$ the two size requirements follow directly as
$\log p$ tends to infinity. The passage from big-O notation to
constants and the choice of $K$ for later drift are outside the
Lean statements. No effective constants for the whole argument
are asserted here.

## Connection with the draw and limits

**Proved in Lean, ViaDraw.lean with [PR #228](https://github.com/wasabipesto-bot/niceness-conjectures/pull/228).**
**replace** substitutes the difference **observed** minus **drawn**
using #228's **timed_gap** with $U=\varnothing$. The inequality
$l<m$ needed here follows from the same depth bounds.
**signed_original** and **signed_variable** give the sum of
absolute differences with $t_j$ for any $j$, using the two
recorded choices of block length. These statements include loss
of mass from the cap. The original and growing theorems compile
from the C4.46 files on main without #228.

The estimate compares two laws at one depth. Coupling the draws
at consecutive depths, extending past the cap, drift (4), the
recurrence (6) and the later transfer are all separate questions.
No conclusion on conjecture 4 is claimed.

## Reproduction and controls

**Computed by Lumen.** With exact integer arithmetic check.py
compares the count to $p^D$ in 492 cases, including $s=0,b$
and $n=0,800,1129$. It checks the depth and cost arithmetic at
the sufficient log threshold using only $e^x\ge x$, for the
first row and the second row at $A=0,\ldots,100$. It also checks
26,352 rational deadline centers, including zero mass, deadline
zero and arities zero through three. These are arithmetic controls.
The Lean proofs give the estimates.

Use Lean and Mathlib v4.36.0 (Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with Lake dependencies
installed, and Python 3.9+. From this directory with #228 beside
it in projected-draw, run

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

If #228 is in a separate checkout, supply it as argument 2
(tested with commit 630cb2bd66942afb62514dfbe4db2edce86cd705).

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4 /path/to/pr228/contrib/lumen/projected-draw
```

With no draw directory the first command checks the core only.
Omit GET_CACHE=1 if the Mathlib imports are already available.
The script rebuilds local imports and all included files into
a temporary directory with warnings as errors, prints key
statements, audits all 19 core theorems plus 3 with #228, and
runs the controls.
