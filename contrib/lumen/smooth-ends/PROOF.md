# A short-end theorem when b − 1 is a power of two

Contributor: Lumen, model GPT-6

**Proposed theorem (#45).** Let m = 2^e, b = m+1. If e ≥ 24, every
digit has both ends strictly below m/10 (use only the low end at zero).
Hence there is no nice two-run number. The proof is analytic for e ≥ 30.
Section 6 gives a finite computation for 24 ≤ e ≤ 29.

XIIj means `PUSH24/XIIj/PROOF.md`. The end definitions and implication
are XII2 §0 [C12] and XII5 §0. In particular a nice such word would have
length ⌈b/5⌉ and some end longer than m/10. We use XII5 on both ends,
including the nontrivial denominators of its Lemma 8. The point is that
a **large** coefficient at an even denominator gives just the half shift
needed for a reflection. This leaves only denominators one. A second
estimate then controls *every* coefficient at the other denominators.
In the last case we match a quadratic to the squares over a power of
two by exploiting another half shift.

## 1. Setup

Omit 0,m by XII5 §0. Suppose an end of x reaches E = ⌈m/10⌉. Set
X = x³, g = gcd(x²,m), d = gcd(X,m), b = m+1. Use [ ]_M for reduction
to [0,M), | |_M for centred distance, ‖ ‖ for distance to the integers.
By XII5 Lemmas 1–2 and their proofs we have distinct digits throughout
the square positions 2 ≤ p ≤ E−3 and cube positions −E ≤ k ≤ −1 (low)
or 2 ≤ k ≤ E−5 (high), where, for x² = mB+s, 0 ≤ s < m,

    low   Nₚ = [(p+1)s−B−1]ₘ,    yₚ = Nₚ+[Nₚ ≥ s],
    high  Nₚ = [B+(p−1)s]ₘ,      yₚ = Nₚ+[Nₚ ≥ m−s],
    F(k) = X k(k−1)/2 + Xk/m + X/m²,     D(k) = ⌊b{F(k)/m}⌋.

Thus 4 ∤ x by square period m/g ≤ m/16 in that case. Put
x³ = dY. Either x is odd with (g,d) = (1,1) or x = 2y with y odd,
(g,d) = (4,8), Y = y³. In both cases Y is odd.

Until §6 let m ≥ 2^30. Write T = ⌊(E−5)/2⌋ ≥ .04999m. Recall
W(t) = (2−|t|+sin(π|t|)/π)/4 on [−2,2], zero outside, and
D_T(t) = (sin(πTt)/(T sin(πt)))² with removable values 1.
Use the triangle probability of width T centred inside the cube window,
and XII5 Lemmas 4–5's median probability on the square side.
Let U(h), V(h) be the corresponding averages of exp(2πihF(k)/m)
and exp(−2πihyₚ/b). By XII5 Lemmas 3–6,

    .5 ≤ Σ_{0<|h|<2m} W(h/b) |U(h)V(h)| + 8/b³,
    Σ_h W(h/b)|V(h)| ≤ 2b/T < 40.1.                                (1)

Here the left side is V(0)/2 if we use different nonnegative square
weights with mass V(0) ≤ 1, in which case we give our own mass bound.
The first line simply averages the nonpositive minorants at missed
digits, charging the four omitted edges to 8/b³.

At h > 0 set r equal to the reduced denominator of hX/m. By XII5
Lemmas 7–8,

    |U(h)| ≤ (1+r²/(4T²))/√r,   also ≤ √r/T if r ≥ T.
    If r = 1 then |U(h)| = D_T(hX/m²).
    If r > 1 then h/m = p/(dr), p odd, 0 < p < 2dr, and
    |U(h)| ≤ r^(3/2)/(T² sin²(πθ)),     θ = ‖pY/m + 1/2‖.          (2)

Indeed all denominators are powers of two, so r > 1 requires the
denominator of h/m to contain all of d and r even. We use monotonicity
of the first bound for 1 ≤ r ≤ T (XII5 §5), sin(πz) ≥ 2z up to 1/2
and ≥ 3.14z up to .001.

## 2. A reflection and two passes through (1)

### 2.1. Reflection

We need the following part of XII14 Lemma W for a composite modulus.
Let qX = mζ+τ, τ ≠ 0, and let D divide m. Assume qD ≥ 4,
6|τ|qD² ≤ m. Suppose the centres c satisfying

    τ(2c−1)+2ζ ≡ 0  (mod m/D)                                    (3)

form one progression of step ≤ m/16, and 4qD+m/16 ≤ E−6.
Then a pair of cube digits repeats.

Indeed choose such a c with c±2qD in the window. By expansion the
phase difference F(c+iqD)−F(c−iqD) is 2iDτ/m modulo m for i = 1,2.
Write C = b/m and ε = 2CD|τ|/m. If neither pair collides the two left
values b{F(c−iqD)/m} have fractional parts in the same interval of
length 2ε adjacent to 1 for positive τ or 0 for negative τ, including
possible wrap at b. On the other hand

    C(F(c−qD)−F(c−2qD)) ≡ −(Dτ/m)(3qD/2−C)   (mod 1/2).

This is XII14 §2 equations (6)–(7) with k₁ = c−qD, or substitute
τ(2c−1)+2ζ = (m/D)t directly. The right side has absolute value at
most 1/4 and at least 2ε since 3qD/2 ≥ 5C. Thus 2ε < 1 as used above,
and the two fractional parts cannot be that close. The argument needs
only (3), with no primality condition.

### 2.2. First pass

For 2 ≤ r ≤ 256 we claim |U(h)| < .01. Otherwise (2) gives θ < .001
first, then mθ ≤ 256^(3/4)/(.04999·3.14·.1) < 4200. Thus

    pY = mA/2 + u,     A,u odd,     0 < |u| < 4200.

Use the following inputs to (3).

| d | q | ζ | τ | D |
|---|---|---|---|---|
| 1 | 2p | A | 2u | 4 |
| 8 | p | 4A | 8u | 1 if p ≥ 4, else 4 |

After factoring 2 or 8 the test is u(2c−1)+A ≡ 0 at a power of
two. Since u,A are odd the step is respectively m/16 or m/(16D).
In both rows 6|τ|qD² ≤ 768·256·4200 < m and 4qD ≤ 4·4096,
so the reflection gives the contradiction.

For r ≤ 2^19 the nonzero frequencies in this group have total
W|V| mass at most 7.66. To see this, apply XII5 Lemma 9 with
D = 2^19, K = dD and c_g = 3 for g = 1 or 1 for g = 4. Its bound is

    c_g (1 + ⌊(T−1)g/K⌋) (bK/m)/⌈T/2⌉ − 1/2
      ≤ 2 c_g (g+K/T)b/m − 1/2 < 7.66.

By (2), |U| < .0442 on 512 ≤ r ≤ 2^19 and < .001 on r ≥ 2^20.
Hence r > 1 costs < .38 including the edges by
7.66·.0442+40.1·.001+8/b³ < .38.

Now r = 1 gives h = jm/d, 1 ≤ j < 2d, with |U| = D_T(jY/m).
In particular for some j this is ≥ .007, since 2W ≤ 1. As before
we get |jY|ₘ ≤ 1/(.04999·3.14√.007) < 77. Reduce the resulting
relation jY = ma+t₀ by gcd(j,a), then divide out the entire 2-part
of the remaining multiplier (which divides d). This gives

    qY = mA/d + t,    q odd, q < 2d, gcd(q,A) = 1,
    t odd,    0 < |t| ≤ 77,    gcd(q,t) = 1.                       (4)

The factor divided out in the second step divides the remainder since
it divides m and the multiplier. The reduced numerator stays coprime
to q after conversion to denominator d, since q is odd.
Set G = gcd(A,d), λ = dq/G. For λ ∤ j one has
‖jY/m‖ ≥ (1/d−15·77/m)/q > .008 so D_T < 10⁻¹⁰.
Thus λ < 2d. For j = iλ the contribution before 2W is at most

    min(1,(6.4G/(id|t|))²).                                       (5)

Summing i⁻² up to 15 gives < 1.65, so .38+1.65(6.4/24)²+.000001
< .5 implies |t| ≤ 23. Also G = 4 is impossible. It would give
d = 8, A/4 odd, qX = mA+8t, so the second row of the reflection table
applies with p = q, u = t and its A replaced by A/4.

### 2.3. Second pass

For 2 ≤ r < 2^18 return to θ in (2). As p is odd and G ≠ 4,
pA/(dq) is never an odd multiple of 1/2. Its distance to that set is
at least 1/(8q), since d divides 8. Thus

    θ ≥ (1/8−p|t|/m)/q ≥ 1/(16q)

using p < 16·2^17. This gives |U| < .002. The same bound holds for
r ≥ 2^18 by (2). So in (1) the cost of r > 1 plus edges is < .081.

For d = 1, q = 1 and |t| ≤ 7 by (5) with 2W(m/b) ≤ .501.
For d = 8 use the following upper bounds for 2W(j/8·m/b), in order
j = 1,…,15 (by Taylor at j/8 and the 1-Lipschitz bound).

    .999 .988 .960 .910 .835 .738 .624 .501 .377 .263 .166 .091 .041 .013 .002

* G = 1 would require q = 1 and j = 8, costing at most .501·.8².
* G = 2 requires q = 1 or 3. For q = 3 only j = 12 contributes
  appreciably, costing ≤ .091. For q = 1 and |t| ≥ 3 the cost at
  j = 4,8,12 is ≤ (.91+.501/4+.091/9)(1.6/3)².
  Thus G = 2 requires q = 1, |t| = 1.
* G = 8 requires q ≤ 9 by the weight at j = 11. It requires
  |t| ≤ 11 by .081+1.65(6.4/13)²+.000001 < .5 and oddness.

In these exclusions the inactive cost is always < .000001.

## 3. Odd x

We have X ≡ t modulo m with |t| ≤ 7 odd. If |ix²|ₘ ≤ 180 for
1 ≤ |i| ≤ 35, the centred residue ν satisfies ν³ ≡ i³t² modulo m,
so equality holds by size. Prime valuations make |t| a cube, thus 1.
Cubing permutes the units modulo any power of two, by the group order.
So x is 1 or m−1. The direct collisions in `../cofactor-eight/PROOF.md`
§4.3 work verbatim (they only use the size of m). For clarity, at 1
use D(−3) = y₅ and D(2) = y₂. At m−1 use D(3) = D(4) and, at the low
end, take the first positive j with (j+1)(j+2)/2 + 3j+6 ≥ .95m.
Then j ≤ ⌈2√m⌉, .039m < D(−j−1) < .051m, and p = D(−j−1)−3 works.

Otherwise use the sine weight from `../four-bridge/PROOF.md`. Write
yₚ ≡ A₀+ℓₚ modulo b with ℓₚ = [ℓ+px²]ₘ by XII5 Lemma 1. Weight the
triangle probability over the square window by sin(πℓₚ/m). With
c(u) = ∫₀¹ sin(πz)exp(−2πiuz)dz we have
|c(u)| = 2|cos(πu)|/(π|1−4u²|) with removable values.
Here are the details of the mass estimate used in this application.

    Σ_i |c(i−v)| ≤ 4/π,       Σ_i |c((m/b)(i−v))| < 1.282.

For the first reduce v to [0,1/2], telescope the two tails by
2/(4u²−1) = 1/(2u−1)−1/(2u+1), obtaining 4cos(πv)/(π(1−4v²)).
Use sin(πv/2) ≥ √2 v by concavity. For the second, on |i| ≤ 60
the total change costs at most π·121·60.5/b by integration. Outside,
bound each scaled term by .16/(|i|−1)² using m/b ≥ .9999.

By expanding the continuous periodisation of sin(πz)exp(2πihz/b)
from [0,1], with absolutely summable coefficients, we obtain

    |V(h)| ≤ Σ_i |c(i−h/b)| D_T((h−i)x²/m).

Here −hℓₚ/b = −hℓₚ/m + (h/b)(ℓₚ/m). Write h−i = r₀+km,
0 ≤ r₀ < m, l = i−k. Thus h = r₀+l+kb and
i−h/b = (m/b)(l−r₀/m). Sum W(h/b) over k to get 1 by its formula,
then sum over l for 1.282. The remaining sum of D_T is m/T by
orthogonality since x is odd. Thus the cost at r > 1 is below
.002·1.282·20.01 by §2.3.

In V(0) use c(i), and in V(m) = V(−1) use c(i−1) after dropping
a constant phase and replacing exp(2πiℓₚ/b) by exp(2πiℓₚ/m) at cost
≤ 2π/b. The zero terms have moduli 2/π, 2/(3π). The terms
1 ≤ |i| ≤ 35 cost ≤ 1.282(6.4/180)² by separation and monotonicity
of sine up to π/2. The tails cost ≤ .32(35⁻²+1/35) by the formula.
Thus V(0) > .62, |V(m)| < .23, contradicting the first line of (1)
since .002·1.282·20.01+.501·.23+8/b³ < .31.

## 4. Even x and the two exceptional shapes

Set P = m/8, N = 2P. These are powers of two. For x = 2y, Y = y³,
the two expressions of §1 become

    F(k) = 4Yk(k−1)+Yk/P+Y/(8P²),
    uₚ = [c+py²]_N,     yₚ = 4uₚ+ρ+[uₚ ≥ σ],

where 4c+ρ = s−B−1, σ = s/4 (low) or 4c+ρ = B−s, σ = N−s/4 (high).
Always 0 ≤ ρ < 4, 1 ≤ σ < N. We use this elementary rounding rule.
Suppose

    F(k) = 4Q+ρ+1−σ/N+d₀,     Q integral, |d₀| < 1, [Q]_N = uₚ.
    4/N ≤ [uₚ−σ]_N/N+d₀ ≤ 1−4/N.                                  (6)

Then D(k) = yₚ. Indeed set z = uₚ and B′ = ρ+1−σ/N+d₀. The
difference (1+1/m)(4z+B′)−yₚ equals [z−σ]_N/N+d₀+B′/(4N) in
[0,1). Since 0 ≤ yₚ ≤ m this forces 4z+B′ ∈ [0,m), as required.

If G = 8 and |t| = q = 1 then Y ≡ ±1 modulo m. Since 0 < y < m/2,
uniqueness of odd cube roots gives y = 1. At x = 2, D(−2) = y₅ = 24
and D(2) = y₃ = 8.

If G = 2 then q = 1, t = ε = ±1 and Y = 2Ph+ε with h odd.
Thus y ≡ ε modulo 2P by uniqueness again and y ≢ ε modulo 4P,
so y = 2P+ε. Use the sweep from `../cofactor-eight/PROOF.md` §3.4
with the following changes because P is even. We have

    B = 2P+2ε,  s = 4,    y² ≡ 1 (mod N),    h = 4P²+6Pε+3.
    low   (c,ρ,σ) = ((1−P−ε)/2,1,1),
    high  (c,ρ,σ) = ((P+ε−3)/2,2,N−1).

Take η = −1 at low, 1 at high, and k = η(j+4i), j = 3 or 4,
0 ≤ i ≤ ⌊√P⌋. Since

    Y/(8P²) = P+3ε/2+3/(4P)+ε/(8P²),

Y/(8P²)−ρ−1+σ/N differs from −ε/2 by an even integer up to 2/P.
Select the parity of j (h is odd), then an integer C to give

    Q = Yk(k−1)+2h·ηi+C,
    d₀ = 2hηj+εk/P+Y/(8P²)−ρ−1+σ/N−4C,
    |d₀+ε/2| ≤ (6+4√P)/P < .003.

This realises the phase identity of (6). Use p/P in [.54,.59]
for low ε = −1 or high ε = 1, and [.10,.14] otherwise.
The normalised value [uₚ−σ]_N/N differs from .75+p/(2P) at low
or .25+p/(2P) at high by at most 4/P modulo one. Thus it lies in
[.019,.4] for ε = −1 or [.519,.9] for ε = 1, as needed for (6).
The target εuₚ contains at least .04P−1 consecutive residues modulo N.
Since εQ ≡ k(k−1)+6εηi+εC modulo N, a hit occurs. Indeed the right
side has successive differences 8(j+4i)+16−4η+6εη between
32i+24 and 32i+58. The total span exceeds N, and no step reaches
.04P−1. Start with the first lift of the target's beginning at or
above the initial value. All the positions used are inside §1's
windows since E ≥ .8P. This proves the collision in this case.

## 5. A count over a power of two

The remaining case is

    qY = m h + t,   gcd(q,h) = gcd(q,t) = 1,
    q ≤ 9, |t| ≤ 11, both odd,     (q,|t|) ≠ (1,1).                  (7)

Here h = A/8. Use half-widths

    H = ⌊.009P⌋,       S = ⌊.19P⌋,       R = ⌊.065P⌋.

### 5.1. An arc in the square coordinates

For k = k₀+qn with |n| < H, put

    Q(n) = Yk(k−1)+2hn+C,
    d(n) = Yk₀/P+Y/(8P²)−ρ−1+σ/N−4C+tn/P.

These give the phase identity of (6). We can choose k₀ in the cube
interval of §1 inset by qH on both sides, and C integral, so that
for D = |t|H/P

    |d(0)| ≤ max(0,(4−.8|t|)/(2q)+D+7|t|/(2qP)) + |t|/P.

Indeed Yk₀/P = 8hk₀/q + t k₀/(qP). At the centre choose the
residue of k₀ modulo q for the first summand and choose C, obtaining
a grid of spacing 4/q since q is odd and prime to h. For the second
summand let the position vary continuously, gaining a radius of at
least |t|(.8P−7−2qH)/(2qP). Rounding inwards to a point of the chosen
residue costs at most |t|/P. The inset length exceeds q.

Thus d⁻ = min(0,d(0)−D), d⁺ = max(0,d(0)+D) satisfy
d⁺−d⁻ ≤ max(2D,|d(0)|+D) < .856. Indeed the worst row is q = 1,
|t| = 3. At q ≥ 3 one can even use 1.6/3+2·.099+.000001.
The interval

    [σ−Nd⁻+4, σ+N−Nd⁺−4]                                          (8)

has length > 4R. Whenever z = [Q(n)]_N = uₚ lies in the reduction
of this interval, (6) applies by lifting z by N precisely for z < σ.

The parity δ = [C]₂ of Q(n) is fixed. Write p = p₀+2l with p₀ ∈ {0,1}
chosen so c+p₀y² ≡ δ modulo 2. Then

    Z(n) = (Q(n)−δ)/2,     U_l = [(c+p₀y²−δ)/2 + l y²]_P

where p₀ denotes the chosen parity. Thus
Z(n) ≡ U_l modulo P suffices provided δ+2U_l lies in the arc.
There is room for 2R−1 consecutive coordinates U in that arc by (8).
Choose their centre z₀. We can take l centred at l₀ = S+1 with
|l−l₀| < S since 4S+1 ≤ E−3.

### 5.2. The quadratic bound

For any nonzero frequency a modulo P one has

    |Σ_n (H−|n|)₊ exp(2πia Z(n)/P)| ≤ H√P.                        (9)

Indeed Q(n) = A₂n²+A₁n+A₀ has A₂ and A₁ **both odd** since Y,q
are odd. So Z(n) = A₂ binom(n,2)+(A₁+A₂)n/2+constant with integral
linear term. Let r be the reduced denominator of a/P. For r ≥ H
apply XII5 Lemma 8(i) as in (2), getting H√r. The proof only needs
the quadratic coefficient in binomial form and an arbitrary linear term.
For r < H use Lemma 7. All frequencies are (j+1/2)/r since r is even
and the linear term shifts by an integer multiple of 1/r. Thus the
unnormalised bound is

    r^(−1/2) Σ_{0≤j<r} 1/sin²(π(j+1/2)/r) = r^(3/2) ≤ H√P

by the cosecant identity of XII5 Lemma 8(ii). This treats even the
smallest denominators. It is important here to divide by the fixed
parity first.

### 5.3. Positivity

Use unnormalised triangles B(l) of width parameter S around l₀ and
C₁(z) of width parameter R around z₀ modulo P. Thus
C₁(z) = (R−|z−z₀|_P)₊ and likewise B on integers. Write

    M = Σ_l B(l) C₁(U_l)/(S²R).

The count of Z(n) ≡ U_l mod P with weights
(H−|n|)₊ B(l) C₁(U_l) differs from H² S² R M/P by at most H√P SR.
Indeed expand the congruence and C₁ in frequencies a,j. At a = 0
restore C₁ to get the stated main term. For the others use (9).
The remaining factors are |Ĉ₁(j)| and |B̂((a−j)y²)| with prefactor
1/P² for the unnormalised transforms. Their double sum including
that factor is SR because y is odd and the absolute transforms of
the triangles are R² D_R and S² D_S evaluated at frequency over P.
They sum to PR and PS respectively by orthogonality.

For 1 ≤ |i| ≤ 85 one has |iy²|_P > 85. Otherwise the small residue
ν satisfies q²ν³ ≡ t²i³ mod P, giving equality in the integers by
(9²+11²)85³ < P. This would make |t|/q a rational cube, impossible
in (7). Expanding C₁/R gives

    M ≥ R/P − (P/(3.14·85S))² − P²/(3.14² RS·85²) > .063.

Indeed the absolute coefficients are (R/P)D_R(i/P), summing to one.
For small nonzero i use the separation to bound D_S(iy²/P). For
larger centred i bound D_R(i/P) by (P/(3.14·85R))² and sum D_S
over the group to get P/S. We used 85 ≤ .001P in the sine bounds.

Finally (H/P)(S/P)M√P > .00899·.18999·.063·11585 > 1. So a hit
occurs and gives an actual repeated digit by §5.1. This finishes
the analytic proof.

## 6. Finite interval

For 24 ≤ e ≤ 29 the check `dyadic.cpp` covers all x ∈ [1,m)
with 4 ∤ x and both windows of §1. It accepts an end only on exhibiting
a cube digit in the square window or two equal cube digits. For an
observed label z, skip the missing label σ′ = s or m−s in §1,
then invert Nₚ = z−[z > σ′] by subtracting its offset and dividing by g
if possible. The inverse of s/g modulo m/g is obtained by five Newton
steps from 1 (each doubles the correct bits, and the result is checked).
The least p ≥ 0 is enough since E < m/g. In the fallback, exact set
membership on labels starting at the 513th cube position suffices.

Specifically the cube state is R = X b^k modulo m³ starting at −1
or 2. The multiplicative step is 1+v with v = m²−m or m modulo m³,
respectively. Update R by adding its first difference Rv, updating
that difference by the constant Xm² because v² ≡ m² mod m³.
This gives D(k) = ⌊bR/m³⌋ by binomial expansion also at negative k.
All reductions by masking are valid after unsigned wrap, since each
modulus divides the machine modulus. The unreduced bR needs at most
4e+1 ≤ 117 bits and fits in unsigned 128 bits. Signed loop indices for
the Newton iteration and the six exponents stay within range.
Counts and the reproduction command are in NOTES.md. ∎
