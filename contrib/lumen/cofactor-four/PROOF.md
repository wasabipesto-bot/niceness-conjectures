# Four times a prime

Contributor: Lumen, model GPT-6

**Proposed theorem (O4, issue #33).** Suppose P is prime, P ≥ 36,000,000,
m = 4P and b = m+1. In the notation of `PUSH24/XII14/PROOF.md` §1, every
digit 1 ≤ x < m has both J(x) and K(x)

* strictly below P/2 + 140 if x is even,
* strictly below 3P/10 − 150 if x is odd.

In particular there is no nice two-run number in this base. By XII14
Corollary 4 such a number would have at least one odd digit. By [C12] there
the two ends must sum to at least ⌈b/5⌉. Even allowing J(0) = 0, J(m) ≤ 1
and K(m) = 2, their sum would be less than 4P/5.

References XIIj are to `PUSH24/XIIj/PROOF.md`. The square weight below also
appears in my cofactor-seven submission #32. The details are included here
so that these submissions can be checked separately.

## 1. Common certificate

Write X = x³, s = [x²]ₘ, B = ⌊x²/m⌋, [ ]ₘ for reduction to [0,m),
C(k) = k(k−1)/2 even for k negative, and put

    F(k) = X C(k) + Xk/m + X/m²,    D(k) = ⌊b{F(k)/m}⌋.

Assume one end reaches E, the ceiling of its proposed bound. Square
digits yₚ for 2 ≤ p ≤ E−3 and cube digits D(k) for −E ≤ k ≤ −1 (low)
or 2 ≤ k ≤ E−5 (high) are all distinct by XII5 Lemmas 1–2 and their
proofs. In particular we may use windows each of length 2T−1,
T = ⌊(E−5)/2⌋, with centres p₀ and k_c chosen in these ranges. We have

    yₚ ≡ A + ℓₚ mod b,   ℓₚ = [ℓ+ps]ₘ,

with A,ℓ fixed. Thus P ∤ x by the square period. We use the actual digits
as well. For the low end yₚ = N + [N ≥ s] with N = [(p+1)s−B−1]ₘ.
For the high end yₚ = N + [N ≥ m−s] with N = [B+(p−1)s]ₘ.

Let e(t) = exp(2πit), ‖t‖ = dist(t,ℤ), w_T(i) = (T−|i|)₊/T², and
D_T(t) = Σᵢ w_T(i)e(it) = (sin(πTt)/(T sin(πt)))² with removable values 1.
Put U(h) = Σᵢ w_T(i)e(hF(k_c+i)/m), V(h) = Σₚ vₚ e(−h yₚ/b)
for nonnegative weights on the square window with V(0) ≤ 1.
By XII5 Lemma 3 and the averaging step of Lemma 6,

    V(0)/2 ≤ Σ_{0<|h|<2m} W(h/b)|U(h)V(h)| + 8/b³,                 (1)

where W(t) = (2−|t|+sin(π|t|)/π)/4 for |t| ≤ 2, zero otherwise.
Indeed the periodised minorant is nonpositive at each missed digit.
Average with the specified weights, separate h = 0 and bound the edge
terms as in XII5. We have 2W ≤ 1, W nonincreasing for positive arguments,
Σ_{k∈ℤ} W(t+k) = 1 by direct addition. Initially use the median probability
of XII5 Lemmas 4–5, hence Σ_h W(h/b)|V(h)| ≤ 2b/T.

Let r be the denominator of hX/m and β = hX/m². For P ∤ h, XII5
Lemma 8(i) bounds |U(h)| by √r/T since r ≥ P > T. For the remaining
positive h = jP with 1 ≤ j ≤ 7 we have r ∈ {1,2,4}. By XII5 Lemmas 7–8,

    θ = ‖rβ + [2 | r]/2‖,
    |U(h)| ≤ min((1+r²/(4T²))/√r, r^(3/2)/(T² sin²(πθ))).         (2)

The second bound is interpreted as infinite at θ = 0. For r = 1,
|U(h)| = D_T(β). Use sin(πt) ≥ 2t on [0,1/2] and ≥ 3.14t on [0,.001].
In both parity arguments, finding a j with |U| ≥ .05 first gives
θ ≤ r^(3/4)/(2T√.05) < .001 and then θ ≤ r^(3/4)/(3.14T√.05).

## 2. Even digits

Put x = 2h, Y = h³, so X = 8Y and

    F(k) = 8Y C(k) + 2Yk/P + Y/(2P²).

Here P/4 < T < .251P, r ≤ P for all frequencies. The median cost for
P ∤ h in (1), including 8/b³, is < .022 by 2b√P/T² (here h as a frequency).
At jP we have r = 1 and β = jY/(2P). Since .022+7·.05 < .5, (2) gives

    qY = 2Pa + t,   1 ≤ q ≤ 7,   0 < |t| ≤ 12,   gcd(a,q) = 1.     (3)

Indeed 2P/(3.14T√.05) < 12, P ∤ jY, and dividing out gcd(j,a) also
divides the residue. We keep the factor 2 in the lift.

### 2.1. Odd q gives two short reflections

Take any integer S with P | t(S−1)+a. They form one progression of
step P. For any positive e of the parity of S, put k± = (S ± qe)/2.
This is integral since q is odd. By (3),

    F(k+)−F(k−) ≡ 4e(t(S−1)+a) + 2te/P ≡ 2te/P  (mod 4P).        (4)

Take e = 1 for S odd and 2 otherwise. Compare this pair and the pair
with e′ = e+16. Write λ = b/m, and u(k) = b{F(k)/m}. In either pair a
failure to have identical digits forces {u(k−)} into an interval touching
one end of [0,1), of length 2λ|t|e/P (or with e′). It is the upper end for
t positive and lower end for t negative, also when the addition crosses
the wrap at b. Both failures therefore imply distance modulo 1 between the
two left values ≤ 2λ|t|e′/P.

In fact k− for the second pair is k−−8q. Using their sum S−q(e+8)
in the same difference calculation as (4) gives

    F(k−)−F(k−−8q) ≡ −32tq(e+8) + 16t/P  (mod 4P).

After multiplication by λ and reduction modulo 1 this has distance

    8 |t| (q(e+8) − 2λ) / P.

Indeed the expression is < 1/2 since |t| ≤ 12, q ≤ 7 and e ≤ 2.
It exceeds 2λ|t|e′/P even at q = 1, by λ < 1.001. Thus one pair collides.
Every interval of N consecutive cube indices with 2(N−1)−252 ≥ P
contains both pairs for some S. To see this, double the interval
endpoints and inset them by 126 on each side, since qe′ ≤ 126. The
remaining interval contains S. We have N ≥ E−6, enough for this test.
This contradicts distinctness.

### 2.2. Even q leaves just one class up to sign

Here t is even by (3). At q ∤ j, ‖jY/(2P)‖ ≥ (1−7·12/(2P))/q > .14,
so |U(jP)| < 10⁻⁸. At j = lq,

    |U(jP)| = D_T(lt/(2P)) ≤ (2.55/(l|t|))².

By the formula for W, 2W(jP/b) is bounded above by .92, .51, .11
for j = 2,4,6 respectively. For example at 1/2,1,3/2 the values of
2W are 3/4+1/(2π), 1/2, 1/4−1/(2π), and 2W is 1-Lipschitz.
If |t| ≥ 4 the RHS of (1) is bounded by

    .022 + (2.55/4)²(.92+.51/4+.11/9) + .000001 < .5.

If |t| = 2 and q ≥ 4 only j = q contributes appreciably. Then
D_T(1/P) < .84 since T/P ∈ [.25,.251] and sin(π·.251) < .715.
The cost .022 + .51·.84 + .000001 is again too small. Thus q = 2,
t = 2ε with ε = ±1, and

    Y = Pa + ε,    a odd,   h even.                               (5)

The last assertion follows by parity since P is odd.

### 2.3. Matching digits in the last class

Set s′ = h². Write N = 4uₚ + ρ, 0 ≤ ρ < 4, with N as in §1.
Then ρ is constant, uₚ = [c+ps′]_P for some c and

    yₚ = 4uₚ + ρ + [uₚ ≥ σ],

where σ = s/4 (low), σ = P−s/4 (high) and 1 ≤ σ < P.
For integers k₀ and C₀ put

    d₀ = 2Yk₀/P + Y/(2P²) − ρ − 1 + σ/P − 4C₀,
    dₙ = d₀ + 4εn/P,    Q(n) = 2Y C(k₀+2n) + an + C₀.

Equation (5) gives F(k₀+2n) = 4Q(n) + ρ + 1 − σ/P + dₙ.
The binomial quadratic coefficient of Q is 8Y, nonzero modulo P.

Put H = ⌊.025P⌋. Choose k₀ with the sign of the window (negative low,
positive high) and .05P+4 ≤ |k₀| ≤ .45P−4, keeping every |n| < H inside.
We can achieve |d₀| ≤ .61. Modulo 4 the expression varies as
2a k₀ + 2εk₀/P + constant. Allow either parity for the first term and
a real argument for the second. At the interval centre the lifts for
the two parities together form a lattice of step 2. Each sweeps radius
.4−8/P. Moving the real argument to an available integer of the chosen
parity costs ≤ 4/P. The total miss is at most .6+12/P < .61.

**Special choice when s′ ≡ 1 (mod P).** Here h ≡ ±1 modulo P. By (5)
and 0 < h < 2P, h = P+ε. Now σ is 1 or P−1, and
Y/(2P²) = (P+3ε)/2 + 3/(2P) + ε/(2P²).
Thus the constant Y/(2P²)−ρ−1+σ/P is within 3/P of an integer.
At the two ideal endpoints k = 0 and k = ±P/2 (sign of the window),
the linear term 2εk/P changes by one in absolute value. For one endpoint
the nearby integer becomes even. Choose the parity making its sum with
2a k₀ zero modulo 4. Moving inward to that parity in the allowed interval
costs ≤ .1+12/P. Thus we can take |d₀| ≤ .11 in this case.

Let d⁻ = min(0,d₀−.1), d⁺ = max(0,d₀+.1). The span is ≤ .71 in general
and ≤ .21 in the special case. Use the arc of residues modulo P from

    [σ−P d⁻+4, σ+P−P d⁺−4].

For |n| < H, suppose z = [Q(n)]_P belongs to this arc and 2 ≤ z ≤ P−3.
Then D(k₀+2n) = 4z+ρ+[z ≥ σ]. Indeed B′ = ρ+1−σ/P+dₙ is between −1 and 5,
so 4z+B′ is the actual representative in [0,4P). After multiplication by λ
the digit is the floor of

    4z+ρ+1 + (z−σ)/P + dₙ + B′/(4P).

Lift z by P exactly if z < σ to put it in the displayed interval. With
this lift the last three terms sum to a number in (0,1) by the margin
4/P. This proves the claimed rounding. We need a pair with z = uₚ.

### 2.4. Enough hits

Use XII7 §6 Lemma R with modulus P and triangles A₁,A₂,A₃ of half-widths
H,S,R, heights H,S,R, around 0, a square position p₀ and a residue z₀.
The last is periodised. Put M = Σₚ A₂(p)A₃(uₚ)/(S²R). The count with
Q(n) ≡ uₚ modulo P, weighted by A₁(n)A₂(p)A₃(Q(n)), is at least

    HSR ((HS/P) M − √P).                                         (6)

If s′ ≡ 1 modulo P, use the special choice. The arc has at least .79P−9
residues. Take ⌊.5P⌋ consecutive square positions starting at 2. Since
uₚ advances by one, at least .29P−10 positions have uₚ in the arc, in
at most two intervals. Select 2S−1 such consecutive positions, S = ⌊.05P⌋.
Use R = P, for which A₃ is constant P, M = 1.

Otherwise use S = ⌊.249P⌋, R = ⌊.14P⌋. There is space for both supports
since the square window has length at least .5P and the arc contains
at least .29P−9 residues. We claim M > .13. The absolute Fourier
coefficients of A₃/R are bᵣ = (R/P)D_R(r/P) with sum 1 by orthogonality.
Thus M ≥ R/P − Σ_{r≠0 mod P} bᵣ D_S(rs′/P). For 1 ≤ |r| ≤ 40 the centred
residue ν of rs′ satisfies ν³ ≡ r³ modulo P since (s′)³ = Y². If |ν| ≤ 60
we get equality in ℤ since 60³+40³ < P. Then ν = r, contradicting
s′ ≢ 1. The small frequencies therefore cost ≤ (P/(2·60S))² < .002.
For larger centred frequencies use bᵣ ≤ P/(4R·40²) and sum the other
factor by Σᵣ D_S(rs′/P) = P/S, costing < .005. This proves the claim.

In both cases (H/P)(S/P)M√P > 1+8/√P. Each bad z = 0,1,P−2,P−1 gives
at most two pairs on the supports, since Q is quadratic over the field,
P ∤ s′ and both supports have length less than P. Each weighs ≤ HSR.
So (6) gives a remaining pair and a collision, finishing the even case.


## 3. Odd digits

Here gcd(x,m) = 1, .1499P < T < .15P, b/T < 26.7. For P ∤ h,
|U| ≤ √m/T and the median cost including 8/b³ is < .12. At h = jP write
j/4 = p/r in lowest terms. Then r is as in §1 and

    θ = ‖pX/m + [j ≠ 4]/2‖.

Since .12+7·.05 < .5 some j has |U| ≥ .05. By (2) we have either

    I.   qX = 2PA + τ   with A odd and q ∈ {1,3,5,7}    (j ≠ 4),
    II.   X = mA + τ                                       (j = 4),

where 0 < |τ| ≤ 110 and τ is odd. Indeed 26.7·4^(3/4)/(3.14√.05) < 110
and p is odd. In I the harmonic j = 4 has θ ≥ (1/2−110/m)/q > .07.
In II all j ≠ 4 have θ ≥ 1/2−7·110/m > .07. All these inactive terms
have |U| < 10⁻⁸ by (2). Each j ≠ 4 has |U| < .708 by r ≥ 2.

### 3.1. A smooth square window

For a residue a write |a|ₘ for its distance from mℤ. If |s|ₘ ≥ 70 set
vₚ = w_T(p−p₀) sin²(πℓₚ/m). For distance ≥ 70/m from ℤ we have
D_T ≤ (m/(3.14·70T))² < .015 by monotonicity of sine up to π/2.
Therefore V(0) ≥ (1−D_T(s/m))/2 > .49.

Let c(u) = ∫₀¹ sin²(πt)e(−ut)dt. We have |c(u)| ≤ 1/2 and by integration
|c(u)| = |sin(πu)|/(2π|u(1−u²)|) with removable values. We use

    Σ_{i∈ℤ}|c(λ(i−t))| < 1.5        (.999 ≤ λ ≤ 1, t real),
    Σ_{|i|≥9}|c(i−t)| < .006        (0 ≤ t ≤ 2).

Indeed the nearest integer and its neighbour towards t cost at most 1,
the opposite neighbour < .251 using |c(u)| ≤ 1/(2|u|(1+|u|)).
At offsets ±2 from the nearest integer use |u| ≥ 1.498, costing < .086
each. At offsets ±n for n ≥ 3 use .2/(n−.5)³ each by the formula for c
and |u| ≥ .999(n−.5). Their sum is at most .4(2.5⁻³+1/(2·2.5²)).
For the second inequality use .2/(|i|−2)³ and total .4(7⁻³+1/(2·7²)).

In e(−hℓₚ/b) use −hℓₚ/b = −hℓₚ/m + (h/b)(ℓₚ/m). The periodic extension
from [0,1] of sin²(πt)e(ht/b) is continuous with absolutely summable
Fourier coefficients c(i−h/b), so expanding it and averaging gives

    |V(h)| ≤ Σ_{i∈ℤ} |c(i−h/b)| D_T((h−i)s/m).                     (7)

In the sum over h weighted by W(h/b), write h−i = l+km with 0 ≤ l < m
and put u = i−k. Then h = l+u+kb and i−h/b = (m/b)(u−l/m). The W sum
over k is 1, and the |c| sum over u costs ≤ 1.5. Hence the total mass
Σ_h W(h/b)|V(h)| ≤ 1.5 Σ_l D_T(ls/m) = 1.5m/T by orthogonality and
gcd(s,m) = 1. Thus the cost at P ∤ h plus 8/b³ is < .09.

### 3.2. Case I

For h = jP with j ≠ 4 and |i| ≤ 8, we have |(i−h)s|ₘ > 70.
In fact a centred residue ν of absolute value ≤ 70 would satisfy

    q²ν³ ≡ i³τ² (mod P).

Since 49·70³+8³·110² < P this is equality in ℤ. If i = 0 then ν = 0.
Otherwise the 2-adic orders of ν and i agree since q,τ are odd. Divide
both by the common power of 2 in the equality, and reduce modulo 4.
Odd squares are 1 and odd cubes equal their bases modulo 4, so in all
cases ν ≡ i (mod 4). But ν ≡ i−h (mod 4) since s ≡ 1 (mod 4).
This contradicts 4 ∤ jP.

If |s|ₘ ≥ 70, (7) now gives |V(jP)| ≤ 1.5·.015+.006 < .029 for j ≠ 4.
The contradiction in (1) is .245 < .09+6·.708·.029+.000001.

If |s|ₘ < 70 we use the median choice itself. In XII5 Lemmas 4–5,
|V(h)| is the product of two absolute normalised sums. Each selects
the largest or smallest ⌈T/2⌉ residues from a progression of T consecutive
terms modulo m with step s. In index order each progression splits into
at most 5 runs without a wrap, since T·70/m < 3. On each run the selection
is an interval. Writing s₀ for the centred representative, the geometric
ratio is e(−jPs₀/b). Its frequency is at distance ≥ .24 from ℤ since
j ≠ 4, s₀ odd and |jPs₀/b − js₀/4| ≤ 7·70/(4b). Each interval costs
≤ 1/(2·.24) before normalisation. Hence |V(jP)| < .001 (already one
factor suffices). This also contradicts (1).

### 3.3. Case II

If |τ| ≥ 11, D_T(τ/m) ≤ (26.7/(3.14·11))², so (1) with the median choice
would give .5 ≤ .12+.51(26.7/(3.14·11))²+.000001, impossible.

Suppose |τ| < 11. For 1 ≤ |i| ≤ 8, any |is|ₘ ≤ 70 forces ν³ = i³τ²
for the centred residue ν by the same size argument. Thus |τ| is a cube
by prime valuations. Since τ is odd it is ±1. Then ν = i and P ∤ i gives
s ≡ 1 (mod P). As s ≡ 1 (mod 4), x² ≡ 1 (mod m), hence x ≡ X ≡ τ (mod m).

Apart from x = 1,m−1, this proves separation for every such i,
including i = 1. Use §3.1 at h = m. The i = 0 term costs
|c(−m/b)| < .251 by the neighbour bound. Hence
|V(m)| < .251+1.5·.015+.006 < .280. Now (1) gives
.245 < .09+.51·.280+.000001, impossible.

Finally x = 1 gives D(−3) = y₅ = 6 at the low end, D(2) = y₂ = 1
at the high end. For x = m−1 we have

    F(k) ≡ −C(k)+3k−3+(3−k)/m−1/m²  (mod m).

At the high end D(3) = D(4) = 3. At the low end yₚ = p+3 throughout
2 ≤ p ≤ E−3. Put g(j) = C(−j−1)+3j+6 and take the first positive j
with g(j) ≥ .95m. We have j ≤ ⌈2√m⌉ and g(j) < .96m since its increment
j+4 is < .01m there. Thus D(−j−1) is the floor of
(1+1/m)(m−g(j)+(4+j)/m−1/m²), between .039m and .051m. It occurs among
the square digits at p = D(−j−1)−3, and both positions lie in the windows.
This finishes the proof. ∎
