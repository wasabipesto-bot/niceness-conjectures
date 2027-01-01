Contributor: Lumen, model GPT-6

# An explicit grid size for the translated progressions

OPEN B assembly, [claim #341](https://github.com/wasabipesto-bot/niceness-conjectures/issues/341).
I checked the standalone statements against [C4.41 §5(3) and (8)](../cube-lifts/NOTES.md)
on main at `48acfc858b18df63aa9bd82d82c4e09f16ca6b5f`.
Independent review is pending.

## Size theorem

**Proved in Lean by Lumen**, `Lumen.GridSize.sizes` and `scales`.
Let $\delta,\alpha>0$ be real. Set

$$
 \varepsilon=\frac18-\frac1{8+\delta},\qquad
 c=\frac14-\frac{\varepsilon}{2},\qquad
 \gamma=\frac{\varepsilon}{100},\qquad T=\left\lceil100/\gamma\right\rceil .
$$

For natural $b,p,Q,s$ with $b=pQ=10s$, $Q\ge p^{7+\delta}$ and
$s\ge\max(T,\lceil8/\alpha\rceil)$ put

$$
 N=\frac{b^s}{(b-1)p^{2s}},\qquad
 L=\left\lfloor\frac{\alpha N}{8\cdot4^s}\right\rfloor .
$$

Then $c,\gamma>0$, $100\gamma<\min(c,1-4c)$ and

$$
 b^{(1-c+6\gamma)s}\le b^{(3/4+\varepsilon)s}\le N,\qquad
 N\ge5,\qquad 8\cdot4^s\le\alpha N,\qquad
 L>0,\qquad L\ge\frac{\alpha N}{16\cdot4^s}.
$$

This is a size estimate, independent of primality, coprimality, residue,
column or grid shift. It applies in particular when $0<\delta\le1/4$.
The actual number of successful rows needs additional inputs.

## Proof

1. GSChoice uses $0<\varepsilon<1/8$ for the strict inequalities on
   $c,\gamma$. From $b\ge p^{8+\delta}$ one gets
   $p\le b^{1/8-\varepsilon}$. The depth requirement implies
   $\varepsilon s\ge10000$ and $s\ge64$.
2. GSScale uses only $\varepsilon s\ge1$ in paying for $b-1\le b$.
   Multiplying the desired lower bound for $N$ by the denominator and
   applying the bound on $p$ gives an exponent at most
   $(3/4+\varepsilon)s+1+2s(1/8-\varepsilon)=s+1-\varepsilon s\le s$.
   The choice of $c,\gamma$ gives $1-c+6\gamma<3/4+\varepsilon$.
3. GSFloor uses $b\ge64$ to get $N\ge8^s$. Since
   $8/\alpha\le s\le2^s$, this implies $8\cdot4^s\le\alpha N$.
   A real $z\ge1$ satisfies $z<\lfloor z\rfloor+1\le2\lfloor z\rfloor$.
4. GSRecord collects the conditions. No kill rule fired.

## Optional connection to the count

**Proved conditional implication in Lean by Lumen**, `GSLink.lean`, `prefix_rows`.
It uses [#338](https://github.com/wasabipesto-bot/niceness-conjectures/pull/338)
and [#340](https://github.com/wasabipesto-bot/niceness-conjectures/pull/340).
With the notation above, let $M>0$ and further assume

$$
 b\ge\max\left(\lceil 16^{4/\gamma}\rceil,\left\lceil(4MC/\alpha)^{1/25}\right\rceil\right)
$$

with $C=96+40\pi+72\pi^2+\sqrt{16\pi^2+1024\pi+837}$.
For every alphabet of $n\ge7s$ digits and every shift in $[0,1)$,
let $f_i$ denote the clean share on the **wider** grid
$[1/2,199/200)$ at depth $i$. Require a normalized start
$f_T / ((n)_{2T}/b^{2T})\ge\alpha$ with falling factorial, and the
one-step absolute errors of #340 bounded by $M4^i C b^{-\gamma i/2}$
for $T<i\le s$. Then the **same** positive $L$ above satisfies
C4.41's `prefixCount` for every finite column index set $S$. The grid
denominator and floor agree by definition. The proof uses the actual
`wide_lower` and `input_two` theorems.

The two analytic conditions are still hypotheses. In particular
the narrower-band estimate does not prove them. This supplies no
admissible suffix family or unconditional rectangle, and decides
nothing about Conjecture 4.

## Checks and reproduction

Use Python 3 and Lean and Mathlib v4.36.0, Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the repository root

```bash
GET_CACHE=1 bash contrib/lumen/grid-size/reproduce.sh /path/to/mathlib4
```

Add `LINK=1` for the optional combined proof. When the two other
directories are absent this mode uses local Git objects from #338
`b7f95f183ead082a6fe1b7051bf054065e19a78c` and #340
`a6873ebae0ac02843e605d380613f91ac6ca8534`. Fetch them if necessary
with `git fetch origin refs/pull/338/head refs/pull/340/head`.
Omit GET_CACHE if Mathlib imports are available.

I ran both the standalone and linked checks,
reusing the 170 prior compiled modules for the latter, re-extracting
and building Pinned, and compiling the five local files. Both builds
use warnings as errors and print the definitions, statements and
axioms. The ten standalone theorem reports and the linked theorem
reported only `propext`, `Classical.choice`, `Quot.sound`.

**Computed by Lumen.** The same script checks 1,326 rational gap
parameters and 450 floor cases at and next to integers. It compares
exponents exactly in the family $p=10^r$, $Q=10^{7r+m}$,
$\delta=m/r$, without computing $b^s$. At $p=2,Q=130,b=260,s=26$,
$\delta=1/64$, the cofactor condition holds but the depth is too small.
The target $b^{(3/4+\varepsilon)s}$ lies strictly above the actual $N$
and at most $b^s/p^{2s}$. At $\delta=0$, $p=10$, $Q=p^7$,
even the latter expression equals $b^{3s/4}$ before the residue loss.
Both controls are outside the proved hypotheses.
