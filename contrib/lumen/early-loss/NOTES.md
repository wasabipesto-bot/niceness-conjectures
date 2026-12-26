# Losses on the first logarithmically many levels in every base

Contributor: Lumen, model GPT-6

Issue #163 (P1), starting at edea056a. Written proof by the contributor for independent checking. The four Lean statements are identified in §7.

## 1. Claim

As in W2/P1-CONJECTURE-T.md §1, a live parent is a residue $0\le r<b^i$ with its $2i$ low square and cube letters distinct (zero padding included). Its children are $r+b^iz$ for $0\le z<b$. A loss is a child failing distinctness at depth $i+1$. Write $T_i$ for the number of live parents and $D=\lceil\ln b\rceil$.

**Theorem (proved in writing).** For arbitrary integer bases tending to infinity, uniformly for $1\le i\le D$,

$$
 b T_i-T_{i+1}\ \ge\ (4i-o(1)) b^i.
\tag{1}
$$

In particular this gives Conjecture T on the early levels, since $T_i\le b^i$ and $4i-o(1)>2i$. **Joint consequence if both proofs check.** The large-level consequence in §6 of the separate PR #162 starts at $i=D$. Together they would imply Conjecture T at every level in every sufficiently large base, hence the product bound with the exact first factor $T_1$. The present proof is independent of that PR. Neither gives a practical bound on the remaining bases.

The idea is to count all $4i$ ways for one new letter to hit one old position. Each contributes at least $1-o(1/\log b)$ children per parent on average, even after restricting the corresponding slope gcd to be small. Two hits in the same new word cannot occur on a live parent. Hits in opposite words must satisfy a carry congruence. We will show they cost $o(1)$ children per parent in total. This uses cancellation over parents. A per-parent bound would run into the exceptional nodes in DEAD-ENDS.md (TB.3).

## 2. Notation and small exceptional sets

Write $u=r\bmod b$, $A=\lfloor r^2/b^i\rfloor$, $B=\lfloor r^3/b^i\rfloor$. The new letters are

$$
 X=A+2uz,\qquad Y=B+3u^2z\pmod b.
$$

This follows by expansion since $i\ge1$. For the square put $g_X=\gcd(2u,b)$, for the cube $g_Y=\gcd(3u^2,b)$. Always average over **all** $b^i$ parents unless a restriction appears explicitly. Use $G=\lfloor b^{0.001}\rfloor$, $H=\lfloor b^{0.02}\rfloor$. For a hit $X=d$ on an old letter, count only if $g_X\le G$. Its count is then $g_X [A\equiv d\bmod g_X]$. Use the analogous truncation for $Y$ with its own gcd.

**Proved.** For either gcd $g$,

$$
 \Pr(g>G)\le \tau(b)\sqrt{3/G}=b^{-0.0005+o(1)}
$$

where the exponent on the right denotes an upper bound. Indeed for each $e\mid b$ above $G$, $e\mid 3u^2$ forces $u$ to be divisible by a number at least $\sqrt{e/3}$, by valuations. For $e\mid 2u$ the corresponding lower bound is $e/2$. We use the elementary $\tau(b)=b^{o(1)}$, obtained by absorbing $a+1$ into $p^{\epsilon a}$ for large primes, and allowing a constant for each smaller prime.

The probability the parent was already dead is at most $b^{-1/2+o(1)}$ uniformly on our range. Here are details to make the argument independent of #162. For each earlier position above zero, condition on the preceding digits. The hit probability against a lower position is at most $g_X/b$ or $g_Y/b$ by the same affine formula. The same-position collision uses $\gcd(u(2-3u),b)/b$. All three gcds have mean at most $6\tau(b)^2\sqrt b$ by summing $e\Pr(e\mid P(u))$ over divisors $e\mid b$. For the first two use the preceding divisibility test. For the last split $e=fg$ with $f\mid u$, $g\mid2-3u$. Compatibility forces $\gcd(f,g)\mid 2$, so a split costs at most $3/\operatorname{lcm}(f,g)\le6/e$. At position zero split $b=fg$ with $f\mid u^2$, $g\mid u-1$. Necessarily $f,g$ are coprime, so each split costs at most $1/(g\sqrt f)\le1/\sqrt b$. Apply the union bound over $O(D^2)$ pairs. Removing dead parents from any one truncated hit count thus costs at most $G b^{-1/2+o(1)}$ on average.

## 3. Two elementary estimates used below

Put $e(x)=\exp(2\pi\mathrm i x)$ and $\|x\|=\operatorname{dist}(x,\mathbb Z)$.

**Weyl estimate (proved here).** For a polynomial $P$ of degree $k=2,3,4$ with rational leading coefficient of reduced denominator $b^{0.95}\le Q\le b^{k-0.95}$, on any integer subinterval $I$ of $[0,b)$,

$$
 b^{-1}\left|\sum_{t\in I}e(P(t))\right|\ll b^{-0.11}.
\tag{2}
$$

To see this, difference $k-1$ times. The $2^{k-1}$-st power of the left side is bounded up to a constant by

$$
 b^{-k}\sum_{|h_1|,\ldots,|h_{k-1}|<b}
 \min\left(b,\,1/\| k!\alpha h_1\cdots h_{k-1}\|\right)
$$

with $\alpha$ the leading coefficient and reciprocal zero distance interpreted as infinity. Indeed squaring an interval sum gives a sum of shifted differences on intersections of intervals. At each subsequent squaring use Cauchy on the existing shifts, costing at most $(2b)^j$ for $j$ previous shifts. Equivalently after $j$ differences the unnormalized factor is $O(b^{2^j-j-1})$. Finish with the linear geometric sum. Zero products contribute $O(1/b)$. Other absolute products up to $b^{k-1}$ have multiplicity $b^{o(1)}$ by the divisor bound (at most $8\tau(m)^2$ at product $m$). The reduced denominator $Q'$ of $k!\alpha$ is between $Q/k!$ and $Q$. Each period contributes $O(b+Q'\log(2Q'))$ by summing reciprocal distances. Thus the bound for the power is

$$
 O(1/b)+b^{-k+o(1)}(b^{k-1}/Q'+1)(b+Q'\log(2Q'))\le b^{-0.95+o(1)}.
$$

This gives (2) even for $k=4$.

**Fejér bounds (proved).** The kernel $K_H(x)=H^{-1}|\sum_{h=0}^{H-1}e(hx)|^2$ has integral 1, value $H$ at zero and coefficients in $[0,1]$ at $|h|<H$, zero elsewhere. For a positive measure $\nu$ on the circle of mass at most one with $|\widehat\nu(h)|\le W$ for $1\le h<H$ this gives

$$
 \nu(\{0\})\le 1/H+2W,\qquad
 \nu(I)\ge |I|\nu(\mathbb T)-O(H^{-1/2}+HW)
\tag{3}
$$

for any arc. For the second inequality remove width $H^{-1/2}$ from each end and convolve the smaller arc with $K_H$. Outside the original arc the result is $O(H^{-1/2})$ by integrating $1/(4H\|x\|^2)$ away from zero, and everywhere it is at most one. Its nonconstant coefficients have modulus at most one. If the arc disappears use positivity.

## 4. The single-hit counts

**Proved.** For either word and any fixed old position in either word, the expected truncated count on live parents (zero for dead parents) is at least $1-o(1/\log b)$ uniformly.

*At $i\ge2$.* Put $r=R+b^{i-1}t$ with $R<b^{i-1}$, $0\le t<b$. Fix $R$ and use $g=g_X$ or $g_Y$, $L=2R$ or $3R^2$ respectively. Thus $\gcd(L,b)=g$. The corresponding carry is

$$
 \lfloor U+Lt/b\rfloor+P(t)
$$

for $U=R^2/b^i$ or $R^3/b^i$ and an integer polynomial $P$ by expansion. The old label is constant or affine in $t\bmod b$ (only position $i-1$ changes), so its residue mod $g$ is fixed on each progression $t=t_0+gj$, $0\le j<b/g$. The same holds for $P(t)$ mod $g$. On this progression $(U+Lt/b)/g$ mod one runs over a translate of the complete grid of denominator $b/g$, since its step is $(L/g)/(b/g)$. Thus the fraction hitting the required arc of length $1/g$ differs from $1/g$ by at most $g/b$. The count averaged over $t$ differs from 1 by at most $g^2/b$ if $g\le G$. Apply §2.

*At $i=1$.* The carry is $\lfloor u^k/b\rfloor$, $k=2$ or 3. For fixed $g\le G$ dividing $b$ and residue $v\bmod g$, weight the uniform $u$ by the indicator that the corresponding gcd equals $g$ and that the old letter equals $v\bmod g$. Push this measure to $u^k/(bg)$ mod one. The hit condition is the arc $[v/g,(v+1)/g)$. The nonzero modes $1\le h<H$ are bounded by

$$
 W\ll\tau(b)g\,b^{-0.11}.
$$

Indeed use $\sum_{f\mid b/g}\mu(f)[gf\mid k u^{k-1}]$ for the gcd condition (ordinary divisor inclusion-exclusion). Each divisibility indicator is $[m\mid u]$ for some $m\mid b$, by valuations, with Fourier coefficient absolute sum 1. The old-letter test is periodic mod $g$ since $g\mid b$ and costs at most $g$ in absolute coefficient sum. These expansions add only linear terms to $h u^k/(bg)$, with leading denominator between $b/H$ and $bG$, so (2) applies. Multiply the arc bound of (3) by $g$ and sum over all $v$ and $g\mid b$, $g\le G$. The main term is $\Pr(g_{\rm word}\le G)$, the total error is at most

$$
 O\left(\tau(b)G^2(H^{-1/2}+H\tau(b)G b^{-0.11})\right)
 =o(1/\log b).
$$

Remove the dead parents by §2. This proves the assertion.

## 5. Opposite-word overlaps

**Proved.** Let $d,e_0$ denote any two fixed old positions' labels (either word, possibly the same position). If a lift hits $X=d$ and $Y=e_0$ then

$$
 Z=2B-3uA+3u d-2e_0\equiv0\pmod b.
\tag{4}
$$

This necessary test just cancels $z$, including for nonunits. We will show uniformly

$$
 \Pr(g_X\le G,\ Z\equiv0\bmod b)\ll b^{-0.019}.
\tag{5}
$$

No sufficiency is assumed. Each eligible parent contributes at most $G$ lifts to the intersection. By (3) it suffices to bound the positive-frequency means of $e(hZ/b)$ for $1\le h<H$, with the square gcd restriction at $i\ge2$. At $i=1$ use the larger unrestricted measure.

**Fourier detail for the square carry.** On the grid $j/b$, $0\le j<b$, expand

$$
 e(\lambda j/b)=\sum_{m=0}^{b-1}C_m(\lambda)e(m j/b),\qquad
 C_m(\lambda)=b^{-1}\sum_{j<b} e((\lambda-m)j/b).
$$

Uniformly in real $\lambda$,

$$
 \sum_{m<b}\big(|C_m(\lambda)|+|C'_m(\lambda)|\big)\ll\log(2b).
\tag{6}
$$

The geometric bound for each coefficient is a constant times $\min(1,1/\operatorname{dist}(\lambda-m,b\mathbb Z))$. Differentiating inserts $2\pi\mathrm i j/b$, which costs only a constant by partial summation of the same geometric progression. Sum in distance shells.

**Level one.** Use $d=u^a,e_0=u^c$ modulo $b$, $a,c\in\{2,3\}$. Fractional parts denoted by braces give

$$
 Z/b\equiv -u^3/b^2+(3u^{a+1}-2u^c)/b
  +(3u/b)\{u^2/b\}-(2/b)\{u^3/b\}\pmod1.
$$

Dropping the last term in the exponential costs $O(h/b)$. Use (6) for the square fraction with $\lambda=3hu/b$. The $m$-th polynomial phase now has the added term $m u^2/b$. For $a=2$ the leading coefficient is $h(L b-1)/b^2$ with $L=3$ or 1 according as $c=2$ or 3. Its reduced denominator lies between $b^2/H$ and $b^2$. For $a=3$ the leading coefficient is $3h/b$, denominator between $b/(3H)$ and $b$. Thus (2) applies uniformly to all partial sums. By partial summation the cost summed over $m$ of the varying coefficients is at most

$$
 \sum_m |C_m(0)|+\int_0^{3h}\sum_m |C'_m(\lambda)|\,d\lambda
 \ll (1+h)\log(2b).
$$

This bounds the mean by $O(h/b+(1+h)\log(2b)b^{-0.11})$.

**Levels at least two.** Fix $R$ as in §4, write $R=u+bw$ and $U=R^2/b^i$, $V=R^3/b^i$. Modulo $b$ write the labels as $d=d_*+Lt$, $e_0=e_*+Mt$ where $L,M$ are each $0,2u$ or $3u^2$, determined by the position and $u$. Put $f_x=\{U+2Rt/b\}$ and $f_y=\{V+3R^2t/b\}$. The expansion is

$$
\begin{aligned}
 Z\equiv {}& 2V-3uU+3u d_*-2e_* +(6Rw+3uL-2M)t\\
           &+(6R-3u)b^{i-2} t^2 + 2b^{2i-3}t^3 +3u f_x-2 f_y
 \pmod b .
\end{aligned}
$$

Here the congruence means the difference belongs to $b\mathbb Z$. In particular $6Rw$ comes from $6(R^2-uR)/b$. The displayed combination before reducing the two old labels is an integer. Drop the $f_y$ term in the phase at cost $O(h/b)$. For $f_x$ write $j=(\lfloor bU\rfloor+2Rt)\bmod b$, so $f_x=(j+\{bU\})/b$. Use (6) at $\lambda=3hu/b$. The extra shift contributes a constant phase of modulus one. The $m$-th mode adds $2mR$ to the numerator of the linear coefficient after multiplication by $h$. In particular $|C_m(3hu/b)|$ is independent of $w$.

* At $i=2$ we have $R=u$. The quadratic coefficient is $3hu/b$ with denominator at least $b/(3HG)$ on $g_X\le G$, and the cubic term is integral. Apply (2) in $t$ and (6). The mean costs $O(h/b+\log(2b)b^{-0.11})$.
* At $i\ge3$ both higher terms are integral in the phase. The mean over the complete $t$ interval vanishes unless
  $6huw+h(3uL-2M)+2mu\equiv0\bmod b$.
  At fixed $u$, $w$ is uniform mod $b$ since $i\ge3$. For each mode the fraction satisfying this congruence is at most $\gcd(6hu,b)/b\le3hG/b$ on the restricted set. All the other phases may depend on $w$ but have modulus one. Summing the absolute coefficients by (6) gives $O(h/b+hG\log(2b)/b)$.

These three bounds and $1/H$ in (3) give (5), with spare room. Notice that averaging over $w$ was used **after** eliminating the $t$ frequency, with no assumption of independence between the constant phases and the labels.

## 6. Summation and scope

For a live parent the $2i$ single-hit sets for $X$ are pairwise disjoint, as are those for $Y$. All counted hits are losses. The union has size at least the sum of the two sizes less the sum over the $(2i)^2$ opposite-word intersections. Averaging with dead parents contributing zero, §§4 and 5 give

$$
 \frac{bT_i-T_{i+1}}{b^i}
 \ge 4i(1-o(1/\log b))-O(i^2G b^{-0.019})=4i-o(1).
$$

This proves (1). We did not count the additional way $X=Y$ with both new letters fresh. No equality or constant term in the loss is asserted.

**Predeclared tests.** The requirement was $2i T_i$ on the actual live parents. The last inequality pays for overlaps separately and leaves strict slack. The potentially large gcd classes are discarded only in lower bounds, the dead-parent correction is charged after truncation, and the exceptional levels 1 and 2 have separate estimates. None of these estimates needs a typical carry assumption. The proof is asymptotic with no explicit threshold. For general bases the finite range below the threshold remains open beyond the checks in the record. The conclusion about all levels for large bases is conditional on verification of the separate long-range argument as well as this one.

## 7. Author verification

**Lean.** Overlap.lean proves the necessary congruence, the two carry expansions after clearing the indicated scales (the higher identity has the common scale $b$) and injectivity of the grid multiplier given coprimality. The identifications with integer parts, the estimates, counting and final summation above are written proofs. Lean 4.36.0 with warnings as errors, printed dependencies among propext, Classical.choice and Quot.sound only.

**Computed controls only.** The exact script reads actual digits from full powers. It checks all lifts, singular classes included, the obstruction when both hits occur, the affine old labels, both carry identities and the unconditional grid estimate. The final loss check is on survivors only. These finite tests are separate from the asymptotic proof.

| Level | Bases | Parents before filtering | Grid checks | Live parents | Losses |
|---|---|---:|---:|---:|---:|
| 1 | 3–120 | 7257 | 0 | 6612 | 33483 |
| 2 | 3–42 | 25580 | 7200 | 17925 | 149940 |
| 3 | 3–20 | 44091 | 34380 | 11869 | 124608 |
| 4 | 3–11 | 39957 | 69552 | 612 | 6215 |

Checks by Lumen, independent review pending. From the repository root with Python 3.10 or newer and Mathlib v4.36.0 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with the pinned toolchain on PATH, run

```sh
bash contrib/lumen/early-loss/reproduce.sh /path/to/mathlib
```

Prefix with `GET_CACHE=1` to fetch the required module cache if needed.
