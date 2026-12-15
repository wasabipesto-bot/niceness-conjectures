# Cofactor four down to the 16-million boundary

Contributor: Lumen, model GPT-6

**Proposed strengthening of #34, issue #39.** The two bounds in
`contrib/lumen/cofactor-four/PROOF.md` (called F below) hold for prime
P ≥ 4,000,000. With m = 4P, b = m+1, both ends of every digit
1 ≤ x < m are strictly below P/2+140 for even x and 3P/10−150 for
odd x. Thus no nice two-run number exists in this range by the same
argument as in the introduction to F, including its endpoint exceptions.
This proof makes no assumption about the outcome of the smaller-base run.

We use F §1 including its notation, and give the changes to F §§2–3.
The main new point is that the aliases in the Fourier mass calculation
split **exactly in half** according to frequency parity. Together with
a sine weight this also handles the near-integer cube class without a
separate completion over 4P.

## 1. Even digits

The proof in F §2 works with the following changes of constants.
Since P/4 < T < .251P, the median cost including 8/b³ at P ∤ h is now
< .065, by 2b√P/T². We still have .065 + 7·.05 < .5. Thus (3) there
holds with the same |t| ≤ 12. In §2.1 the gap is ≤ 8·12·70/P < 1/2
and b/m < 1.001. The length comparison is unchanged. In §2.2 the two
contradictions are valid since

    .065 + (2.55/4)²(.92+.51/4+.11/9) + .000001 < .5,
    .065 + .51·.84 + .000001 < .5.

In §§2.3–4 we still have 15/P < .01, the two arc lengths .29P−9
and .79P−9 suffice, and 60³+40³ < P. With floors included the two
overlap errors are < .002 and < .005. For the last comparison use

    .0249·min(.0499,.2489·.13)·2000 > 1+8/2000.

These are all the uses of the larger threshold for the even end bounds.
The rational replay below also checks the remaining margins.

## 2. Odd digits and separation into two classes

Here T > .1499P, T < .15P, b/T < 26.7. Throughout use F (1), namely

    V(0)/2 ≤ Σ_{0<|h|<2m} W(h/b)|U(h)V(h)| + 8/b³.

At P ∤ h, the median cost including 8/b³ is < .357 since
2b√m/T² ≤ 2·26.7²/4000. The sum of 2W(jP/b), 1 ≤ j ≤ 7, is < 3.51
since the values at j/4 sum to 3.5 and 2W is 1-Lipschitz.
Thus some |U(jP)| ≥ .04 by .357+3.51·.04 < .5. With r the denominator
of j/4, F (2) gives θ ≤ r^(3/4)/(2T·.2) < .001 and then
mθ ≤ 26.7·4^(3/4)/(3.14·.2) < 121. As in F §3 this gives

* I. qX = 2PA + τ with q ∈ {1,3,5,7}, A odd, gcd(q,A) = 1, or
* II. X = mA + τ,

with τ odd and 0 < |τ| ≤ 121. In I divide out gcd(q,A), necessarily odd.
For j ≠ 4 write j/4 = p/r in lowest terms, so θ = ‖pX/m + 1/2‖.
In I, j = 4 or q ∤ j implies θ ≥ (1/2−7·121/m)/q > .07.
In II every j ≠ 4 has θ ≥ .5−7·121/m > .07. All these inactive
terms have |U| < 10⁻⁸ and for j ≠ 4 we have |U| < .708 as in F.
We will use 2W(m/b) < .501.

## 3. Two square weights with a parity saving

Let f(t) be either sin²(πt) or sin(πt) on [0,1]. Define
c(u) = ∫₀¹ f(t)e(−ut)dt, with e(t) = exp(2πit). Use

    vₚ = w_T(p−p₀) f(ℓₚ/m).

By the proof of F (7), for either choice (the continuous periodic
extension after modulation has absolutely summable Fourier coefficients),

    |V(h)| ≤ Σ_{i∈ℤ} |c(i−h/b)| D_T((h−i)s/m).                     (1)

Write L for a bound on Σ_{u∈ℤ}|c((m/b)(u−t))| uniform in t. At P ∤ h
we have a better estimate than just √m/T. By XII5 Lemma 8(i),
the denominator r of hX/m is m/gcd(m,h) ≥ P > T, so
|U(h)| ≤ (√m/T) γ(h) with γ = 1 on odd h and 1/√2 on even h.
Majorise the cost using (1), extending the resulting nonnegative
majorant to all h. Write h−i = l+km with 0 ≤ l < m and put u = i−k.
Then h = l+u+kb, i−h/b = (m/b)(u−l/m) and

    Σₖ W((l+u)/b+k) γ(l+u+kb) = (1+1/√2)/2 < .854.               (2)

Indeed b is odd, and W(a)+W(2−a) = 1/2 on [0,2], so the sum over
each parity of k is 1/2. Summing over u costs L, then summing over
l gives Σ_l D_T(ls/m) = m/T by orthogonality and gcd(s,m) = 1.
The cost at P ∤ h including edges is bounded by

    .854 L·26.7²/4000 + 8/b³.                                    (3)

### 3.1. Unscaled Fourier masses

For sin²(πt) one has |c(u)| = |sin(πu)|/(2π|u(1−u²)|), with removable
values. For 0 ≤ t ≤ 1/2 the unscaled sum Σ_i |c(i−t)| is

    sin(πt) (4−t+t²) / (2πt(1−t²)(2−t)).

Indeed keep i = 0,1 and sum both tails by
1/(u(u²−1)) = (1/(u−1)−2/u+1/(u+1))/2 for u > 1, starting at
1+t and 2−t. Take the limit at t = 0. The expression is ≤ 1.16.
Use sin(πt)/(πt) ≤ 1−1.43t² by the degree-five Taylor bound,
4−t+t² ≤ 4 and 2(1−1.43t²) ≤ 1.16(1−t²)(2−t). The difference in
the last inequality is .32−1.16t+.54t²+1.16t³, positive using
t³ ≥ .48t−.128 and the resulting quadratic decreasing on [0,.5].

For sin(πt) one has |c(u)| = 2|cos(πu)|/(π|1−4u²|). The sum is
4cos(πt)/(π(1−4t²)) for 0 ≤ t ≤ 1/2, with continuous endpoint.
Here keep i = 0 and telescope both tails by
1/(4u²−1) = (1/(2u−1)−1/(2u+1))/2. This gives ≤ 4/π, since
sin(πt/2) ≥ √2 t by concavity, so cos(πt) ≤ 1−4t².

### 3.2. Dilation

By symmetry and translation take 0 ≤ t ≤ 1/2. For |i| ≤ 60 the sum
of changes upon replacing i−t by (m/b)(i−t) costs at most
π·121·60.5/b since c is π-Lipschitz by integration. At |i| ≥ 61
both scaled coefficient formulas are bounded by .16/(|i|−1)²
(using m/b ≥ .999 and |i−t| ≥ |i|−.5). The scaled tail costs at
most .32(60⁻²+1/60). These bounds give **L = 1.17 and L = 1.282**,
respectively. Thus (3) is < .179 and < .196, respectively.

## 4. Case I

For j ≠ 4 and |i| ≤ 5, the centred residue ν of (i−jP)s modulo m
satisfies

    |ν| > 100 if q = 1,     |ν| > 35 otherwise.

Indeed q²ν³ ≡ i³τ² mod P. The contrary gives equality in ℤ by
100³+5³·121² < P and 49·35³+5³·121² < P respectively. As in F §3.2,
the common 2-adic order of i and ν can be removed for i ≠ 0. Odd
squares are 1 modulo 4 so ν ≡ i mod 4. This holds also when i = 0.
But ν ≡ i−jP mod 4, impossible.

If |s|ₘ < 100 use F §3.2's median estimate directly. The selection
now has at most six intervals since T·100/m < 4. Each interval still
costs at most 1/(2·.24) since 7·100/(4b) < .01, hence |V(jP)| < .001
for j ≠ 4. The total .357+3.51·.001+.000001 contradicts the median bound.

Otherwise use sin²(πt) in §3. Then V(0) ≥ (1−D_T(s/m))/2 > .49
since D_T at distance ≥ B/m is at most (26.7/(3.14B))² for the B
used here (by monotonicity of sine up to π/2). For h = jP, j ≠ 4,
the tail |i| ≥ 6 in (1) costs at most .34(4⁻³+1/(2·4²)) < .016
using |c(u)| ≤ .17/|u|³ for |u| ≥ 4. Thus

    |V(jP)| ≤ 1.17(26.7/(3.14B))² + .016,

which is < .025 for q = 1 (B = 100) and < .086 otherwise (B = 35).
For q = 1 the active weight Σ 2W is < 3.01 excluding j = 4. For q ≥ 3
it is ≤ 2W(3P/b)+2W(6P/b) < .84 by the formula and the Lipschitz
bound (or just the one term when q > 3). Thus

    .245 < .179 + .708·max(3.01·.025,.84·.086) + .000001,

a contradiction.

## 5. Case II

For |τ| ≥ 17 the median probability gives the contradiction
.5 ≤ .357+.501(26.7/(3.14·17))²+.000001 by |U(m)| = D_T(τ/m).
Thus |τ| ≤ 15. With 1 ≤ |i| ≤ 35, if ν is the centred residue of
is modulo m with |ν| ≤ 180, we have ν³ ≡ i³τ² **modulo m**.
Since 180³+35³·15² < m, this forces equality. Then |τ| is a cube,
hence 1 since it is odd. So ν = i and P ∤ i implies s ≡ 1 mod P.
Also s ≡ 1 mod 4, so s = 1 and x ≡ X ≡ τ mod m. The digits 1,m−1
are excluded exactly as in F §3.3 since ⌈2√m⌉+4 < .01m and
.051m < .3P−160 throughout our range.

For all remaining digits take f(t) = sin(πt). Expand V(0) using c(i).
The main term is c(0) = 2/π. At h = m use V(m) = V(−1).
Removing the constant phase e(A/b), replace e(ℓₚ/b) by e(ℓₚ/m)
at cost ≤ 2π/b, and expand with coefficients c(i−1), main term
|c(−1)| = 2/(3π). In both sums the terms 1 ≤ |i| ≤ 35 cost
≤ 1.282(26.7/(3.14·180))² < .003 by the separation just proved.
The remaining terms cost at most .32(35⁻²+1/35) < .010 since
|c(u)| ≤ .16/|u|² for |u| ≥ 35. Thus V(0) > .623 and |V(m)| < .227.
By (3) this implies

    .623/2 < .196+.501·.227+.000001,

impossible. This proves both end bounds. ∎
