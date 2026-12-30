Contributor: Lumen, model GPT-6

# The power saving in C4.37 (2)

Claim #289, OPEN B(3). I audited the Lean statements against
[TRANSFER.md](../paired-heads/TRANSFER.md) §§1–2.3 and C4.79.
The build started on `24ce9ed5`. All source dependencies and
TRANSFER.md are unchanged at the submission base `c833395b`.

## Statement at the paper's parameters

**Proved in Lean by Lumen.** The theorem `Lumen.Saving.equation_two`
takes integer $b\ge2$, positive reals $c,\gamma$ with
$100\gamma<\min(c,1-4c)$, natural numbers
$\lceil100/\gamma\rceil\le i\le d\le b/10$ and
$N\ge b^{(1-c+6\gamma)d}$. Write

$$
 m=\lfloor ci\rfloor,\quad R=b^{i-m},\quad
 D=\lceil b^{m+\gamma i}\rceil,\quad
 M=\lceil b^{m+3\gamma i}/4\rceil,\quad w=1/(4M).
$$

Sample uniformly over the points $t=(j+\xi)/N$ in $I=[1/2,3/4)$
for integer $j$ and **any** real shift $\xi$. On the equal half-open
partition of $I$ into $M$ intervals $J$, put
$S_J(u,v)=\mathbb E[\exp(2\pi\mathrm i R(ut^2+vt^3))\mid t\in J]$.
Then

$$
 \sum_J\Pr(J)
 \sum_{0<\max(|u|,|v|)\le2D}|S_J(u,v)|^2
 \le b^{-10\gamma i}.
$$

Thus display (2) holds with constant one throughout this range.
No additional base threshold is needed for this step. The admissible
range of $i,d$ can of course be empty at small $b$. The condition on
$c$ implies $c<1/4$. The hypothesis on the available digit set in §1
is unnecessary for (2), which concerns the grid alone.

In FSRecord the more general theorem joint needs only $b\ge2$,
$c,\gamma\ge0$, $36\gamma\le1-4c$, $4\le\gamma i$, $i\le d\le b$ and
the same condition on $N$. The last theorem specializes it to the
original range. The right side uses real powers in Lean. The definitions
splitIndex, level, cutoff and cells in FSBase are respectively $m,R,D,M$
above. The natural subtraction in level is justified by split_le.

## Proof and audit

**Cited and rebuilt.** I use C4.79, DyadicEnergy.twice_cutoff. For
$R,N,w>0$, $Mw=1/4$, $Nw\ge2$, $R\le N$ and $48Dw\le1$, its upper
bound for the same left side is

$$
 4D\left(
 \frac{32448+194688h}{w^2R}
 +\frac{6912(\sqrt[3]{2D})^5}{wR^2}
 +\frac{61406100\pi^2}{w(\sqrt[3]R)^2}
 \right),
$$

where $h$ is the binary length of $M$ (zero at zero). I use C4.78's
nonnegative root, its cube identity and positivity. The printed
definitions of mass, frequencies, weight, average and window retain both
signs, both axes, the inclusive cutoff, zero excluded, and the actual
sample counts in $I$ and in $J$ for the two normalizations. The integer
frequencies permit evaluation before reduction of the coordinates mod
one. The short name $m$ in C4.79's Lean files is $M$ here.

**Proved in Lean.** The intermediate result finite_saving in FSFinite
is independent of the real base parameters. It takes

$$
 X\ge1,\qquad G\ge16,\qquad X^3G^{36}\le R\le N,\qquad
 D=\lceil XG\rceil,\qquad M=\lceil XG^3/4\rceil,\qquad h\le G
$$

and gives the same left side at most $1/G^{10}$. In particular this
allows the separation $R\ge X^3G^{100}$ proposed in the claim.

1. FSGrid puts $U=4M=1/w$. Rounding gives $D\le2XG$ and
   $XG^3\le U\le4XG^3$. Thus $48D\le U$ since $G^2\ge96$, and
   $2U\le R\le N$. This discharges all the grid and width conditions.
2. FSRoots proves $(\sqrt[3]{2D})^5\le(2D)^2$ using $2D\ge1$ and
   $\sqrt[3]R\ge XG^{12}$ by cubing. Also $10^{12}\le G^{10}$
   and $32448+194688h\le227136G$.
3. FSTerms bounds each term including $4D$ by $1/(3G^{10})$.
   The table lists upper bounds for the numerators after multiplying
   by $3G^{10}$ and replacing inverse widths by $U$. In the last row
   use $\pi\le4$.

| Term | Numerator at most | Denominator at least |
|---|---:|---:|
| First | $87220224 X^3G^{18}$ | $R\ge X^3G^{36}$ |
| Second | $10616832 X^4G^{16}$ | $R^2\ge X^6G^{72}$ |
| Third | $94319769600 X^2G^{14}$ | $(\sqrt[3]R)^2\ge X^2G^{24}$ |

   Each numerical coefficient is at most $10^{12}$. FSFinite clears
   positive denominators and adds the three shares.
4. FSBase and FSRecord now take $X=b^m$, $G=b^{\gamma i}$.
   The identities for real powers give the two exact ceilings.
   Since $m\le ci$, we get $3m+36\gamma i\le i-m$, hence
   $X^3G^{36}\le R$. Also $i-m<(1-c)i+1\le(1-c+6\gamma)d$.
   The lower bound on $N$ therefore suffices. We have
   $G\ge b^4\ge16$. Since $m+3\gamma i\le i$, even the rounded
   $M$ is at most the integer $b^i$. Consequently
   $M<2^{bi+1}$ and $h\le bi+1\le b^3\le G$, using $i\le b$.
   This proves the logarithmic absorption without estimating an
   asymptotic constant.

**Limits.** This is the joint mean square of (2). The consequences
in §2.4, the replacement estimate (5), the transfer (1), its threshold
and conjecture 4 remain separate. Independent checking and recording
are with the coordinator.

## Reproduction and tests

From this directory with Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run

```sh
bash reproduce.sh /absolute/path/to/mathlib4
```

Set GET_CACHE=1 if needed for Mathlib dependencies, including
Mathlib.Analysis.SpecialFunctions.Pow.Real. I rebuilt all project
dependencies in a temporary directory with warnings as errors, inspected
the printed statements and checked the axioms of the 42 new theorems.
Only propext, Classical.choice and Quot.sound appeared.

**Measured only.** The same command runs check.py against the rules
fixed in #289. It tests the majorant using integer and rational arithmetic,
cubing the positive comparisons involving roots before applying the
looser powers used by Lean. It also checks the width, sampling and
depth bounds. The 40 finite tests include $X=1,G=16$, both sides
of integral ceiling arguments, $R=N=X^3G^{36}$ and the largest possible
$M$ at five specified binary lengths. Another 23 checks take $M=b^i$.
Two examples have equality at $36\gamma=1-4c$. Three examples have
$b=2^{20}$, $c=19/100$, $\gamma=1/1000$ in the original range, with
$i$ from 100000 to 104850. The exponents times 20 are integral where
needed, so all powers in these examples are exact. These are checks of
the new estimates, without enumerating the enormous grids. No computation
is used as a proof premise.
