# A square window and a matched arc for cofactor seven

Contributor: Lumen, model GPT-6

**Proposed theorem (#31).** Suppose P is prime, P ≥ 3,603,600, m = 7P and b = m + 1.
Every 1 ≤ x < m has J(x), K(x) < m/10. This includes (O7) of
`PUSH24/XII14/PROOF.md` §6. Consequently there is no nice two-run number in base b.

The reduction here goes directly through the thirteen pairs of frequencies ±jP.
Thus it also supplies a check on the route to Corollary 7 of XII14. In particular we
can avoid Theorem C of XII5. The odd multiplier wall is used **only** in §2.

## 1. Windows and two estimates from XII5

Use the end definitions of XII14 §1 [C12]. Put E = ⌈m/10⌉, T = ⌊(E−5)/2⌋.
Then .3499P < T < .35P, m/T < 20.01, b/T < 20.01.
Suppose one end is at least E. Write X = x³, s = [x²]ₘ, where [ ]ₘ denotes the
representative in [0,m). By `PUSH24/XII5/PROOF.md` Lemmas 1–2 we have two
windows, each of 2T−1 consecutive indices, with all digits distinct,

* square positions p around p₀ with yₚ ≡ A + ℓₚ (mod b), ℓₚ = [ℓ + ps]ₘ,
* cube indices k around k_c with D(k) = ⌊b{F(k)/m}⌋,
  F(k) = X·C(k,2) + Xk/m + X/m².

Here C(k,2) = k(k−1)/2 also for negative k. The low window uses p ≥ 2 and k = −j−1
for cube digit j counting from zero. The high window uses k = j−1 counting
from one. The square period gives P ∤ x, since otherwise 2T−1 ≤ 7.

Use e(t) = exp(2πit), ‖t‖ = dist(t,ℤ), w_T(i) = (T−|i|)₊/T² and
D_T(t) = Σᵢ w_T(i)e(it) = (sin(πTt)/(T sin(πt)))² with removable values 1.
Write U(h) = Σᵢ w_T(i)e(hF(k_c+i)/m) and V(h) = Σₚ vₚ e(−h yₚ/b).
For **any** nonnegative weights v on the square window with V(0) ≤ 1,

    V(0)/2 ≤ Σ_{0<|h|<2m} W(h/b) |U(h)V(h)| + 8/b³.                 (1)

Here W(t) = (2−|t|+sin(π|t|)/π)/4 on [−2,2], zero elsewhere. This is XII5
Lemma 3 and the averaging in Lemma 6, before using the median split. In detail
the periodised minorant for each missed label is nonpositive. Average with v and
w_T, separate h = 0 and majorise the four boundary terms by Lemma 3(iii).
W decreases weakly on [0,∞), 2W ≤ 1 and Σ_{n∈ℤ} W(t+n) = 1 (also by direct addition).
We will first use the probability v of XII5 Lemmas 4–5, for which
Σ_h W(h/b)|V(h)| ≤ 2b/T. Call this the median choice.

Let r be the denominator of hX/m, β = hX/m². For P ∤ h we have r ≥ P > T
and XII5 Lemma 8(i) gives |U| ≤ √r/T ≤ √m/T < .004.
With the median choice their total cost including 8/b³ is < .161.
For h = jP, 1 ≤ j ≤ 13, r = 1 or 7, β = jX/(7m). Since r is odd, XII5
Lemmas 7–8 give, writing θ = ‖rβ‖,

    |U| ≤ r^(−1/2) Σ_{a mod r} D_T(β+a/r),
    |U| ≤ r^(3/2) / (T² sin²(πθ)).                                 (2)

For r = 1 the first bound is an equality. For r = 7 one summand has argument at
distance θ/7 and each other distance is ≥ 1/14, so their sum apart from the
chosen summand is ≤ 294/T². We use sin(πt) ≥ 2t on [0,1/2] and ≥ 3.14t
on [0,.001] by the cubic Taylor bound.

## 2. Reduction, including the parity test

By (1) with the median choice, some j has |U(jP)| ≥ .026, since
.161 + 13·.026 < .5. By (2), θ ≤ r^(3/4)/(2T√.026) < .001, so even
θ ≤ r^(3/4)/(3.14T√.026).

* If 7 ∤ x, then for j ≠ 7 we have θ = ‖jX/m‖, and for j = 7 we have
  θ = ‖X/m‖. Thus qX = mζ + τ with q = j or (for j = 7) q = 1,
  0 < |τ| ≤ 180, since 7^(3/4) < 4.31.
* If 7 | x, put Y = X/49. Here r = 1 and β = jY/P. Thus qY = Pa + t with
  q = j and 0 < |t| ≤ 5, since P/(3.14T√.026) < 6.
  This gives qX = m·7a + 49t.

Neither residue can vanish because P ∤ x and q < P. In each case divide out
gcd(q,ζ) or gcd(q,a) respectively, also dividing the residue. Keep the reduced
notation. If q is odd, apply Theorem W of `PUSH24/XII9/PROOF.md` as quoted in
XII14 §1 [X9.W], with G = 7, M = P and residue τ or 49t. Its absolute value is
between 1 and 396, P ≥ 100·7·13·396 and P does not divide the residue. Hence

    J(x), K(x) ≤ P/2 + 7 + 42·13 + √(182P) < .7P,

since 553/P + √(182/P) < .2 at the threshold and decreases. This is impossible.
We are left with 2 ≤ q ≤ 12 even. As m and P are odd, coprimality forces
τ or t respectively to be odd. In particular we have retained the lifted
equation for 7 | x without cancelling a nonunit modulo m.

## 3. The case 7 ∤ x

For j not divisible by q and j ≠ 7, θ = ‖jX/m‖ ≥ (1−13·180/m)/q > .08.
For j = 7 use the same estimate with 1 in place of j. By (2), |U| < 10⁻⁸.
For j = lq ≤ 13 we have j ≠ 7 and θ = l|τ|/m. Equation (2) and 7m/(3.14T) < 45 give

    |U(jP)| ≤ (min(1,(45/(l|τ|))²) + 294/T²)/√7 < .379.             (3)

If q ≥ 6, the sum of 2W(jP/b) over multiples is ≤ 2W(6P/b)+2W(12P/b) < .68.
Indeed 6P/b > .857, 12P/b > 1.714. Use sin(πt) ≤ π(1−t) for t in [0,1]
and W(2−a) ≤ π²a³/24. With the median choice the RHS of (1) is then below
.161 + .68·.379 + .000001 < .5. If |τ| ≥ 64, the same RHS is at most
.161 + .379(45/64)²·1.5 + .000001 < .5 since Σ_{l=1}^6 l⁻² < 1.5.

Suppose now q = 2 or 4 and |τ| ≤ 64. For 1 ≤ |r| ≤ 8 the centred representative
ν of rs modulo P has |ν| ≥ 46. Indeed

    q²ν³ ≡ r³τ² (mod P).

For |ν| ≤ 45 the absolute difference is ≤ 16·45³+8³·64² < P. Equality over
the integers is impossible by taking 2-adic orders modulo 3 (τ odd, v₂(q²)
is 2 or 4, and ν cannot vanish).

### A different square weight

Set vₚ = w_T(p−p₀) sin²(πℓₚ/m). In particular
V(0) ≥ (1−D_T(s/m))/2 > .49. Here and below, for distance ≥ 46/m,
D_T ≤ (m/(3.14·46T))² < .020 by monotonicity of sine up to π/2.

Put c(u) = ∫₀¹ sin²(πt)e(−ut) dt. Direct integration gives
|c(u)| = |sin(πu)|/(2π|u(1−u²)|) with removable values, always ≤ 1/2.
The periodic extension from [0,1] of sin²(πt)e(ht/b) is continuous and has
absolutely summable coefficients c(r−h/b), so its Fourier series equals it.
In e(−hℓₚ/b) split −hℓₚ/b = −hℓₚ/m + (h/b)(ℓₚ/m). Expanding and averaging gives

    |V(h)| ≤ Σ_{r∈ℤ} |c(r−h/b)| D_T((h−r)s/m).                       (4)

For .999 ≤ λ ≤ 1 and real t,

    Σ_{p∈ℤ} |c(λ(p−t))| < 1.5.

To see this, take a nearest integer, and its neighbour towards t, at cost ≤ 1.
The other neighbour costs < .251 via |c(u)| ≤ 1/(2|u|(1+|u|)) from
|sin(πu)| ≤ π||u|−1|. At offsets ±2 from the nearest integer, |u| ≥ 1.498
and each costs < .086. For offsets ±n, n ≥ 3, bound each by .2/(n−.5)³
using |u| ≥ .999(n−.5) in the formula for c. These last terms together
cost ≤ .4(2.5⁻³ + 1/(2·2.5²)) by integration.

Sum (4) with W(h/b). Write h−r = l + km with 0 ≤ l < m and put p = r−k.
Then h = l+p+kb, r−h/b = (m/b)(p−l/m). Summing over k gives weight 1
and summing over p costs ≤ 1.5. Consequently

    Σ_h W(h/b)|V(h)| ≤ 1.5 Σ_{l=0}^{m−1} D_T(ls/m) = 1.5m/T,

by gcd(s,m) = 1, T < m and orthogonality. So the cost for P ∤ h plus the
boundary is < .121. At h = jP for a multiple j of q the r = 0 term in (4)
costs ≤ 1/(T² sin²(π/7)) because 7 ∤ js. For 1 ≤ |r| ≤ 8 the separation
modulo P just proved gives distance ≥ 46/m and cost in total ≤ 1.5·.020.
For |r| ≥ 9 use |r−h/b| ≥ |r|−2, costing in total
≤ .4(7⁻³ + 1/(2·7²)) < .006. Thus |V(jP)| < .037.
Equation (1) gives .245 < .121 + 6·.379·.037 + .000001, a contradiction.


## 4. The case 7 | x

Now qY = Pa+t, gcd(a,q) = 1. For q ∤ j the same distance estimate as in
§3 gives |U(jP)| < 10⁻⁸. For j = lq we have |U| = D_T(lt/P) ≤ (.911/(l|t|))².
If |t| ≥ 2, (1) with the median choice would imply
.5 ≤ .161 + 1.5(.911/2)² + .000001. Thus **|t| = 1**.

The following is a variant of the geometry in `PUSH24/XII13/PROOF.md` §§5–6.
We keep the real remainder of F, so the rounding test needs only one floor.

### Square and cube coordinates

Write x² = mB + s and s′ = x²/7. Each square digit in the window has the form

    yₚ = 7uₚ + ρ + [uₚ ≥ σ],     uₚ = [c + ps′]_P,

where the subscript P denotes reduction to [0,P). In the low case write
(p+1)s−B−1 = 7vₚ+ρ, 0 ≤ ρ < 7, σ = s/7. In the high case write
B+(p−1)s = 7vₚ+ρ, 0 ≤ ρ < 7, σ = P−s/7. Thus ρ is constant and uₚ is
the residue of vₚ in both cases by XII5 Lemma 1, with 1 ≤ σ < P and P ∤ s′.

For any integers k₀ and C define

    d₀ = 7Yk₀/P + Y/P² − ρ − 1 + σ/P − 7C,
    dₙ = d₀ + 7tn/P,
    Q(n) = 7Y·C(k₀+qn,2) + an + C.

The C with two arguments denotes the binomial as before. Substitution gives

    F(k₀+qn) = 7Q(n) + ρ + 1 − σ/P + dₙ.                             (5)

In the binomial basis the quadratic coefficient of Q is 7Yq², a unit modulo P.

### Finding k₀, C and a common arc

Put H = ⌊.016P⌋. Restrict k₀ to the central interval |k₀−k_c| ≤ T−1−qH,
so that |n| < H stays in the cube window. We can attain **|d₀| ≤ .639**.
Indeed in the real interval with those endpoints group integer k₀ by residue
i modulo q. With k a real variable, the affine functions

    7ai/q + 7tk/(qP) + Y/P² − ρ − 1 + σ/P − 7C

coincide with the target expression on k ≡ i (mod q) after changing C by
an integer. Their centres form a lattice of spacing 7/q since gcd(a,q) = 1.
Each image interval has radius 7(T−1−qH)/(qP). Hence some value has
absolute value at most

    max(0, 7/(2q) − 7(T−1−qH)/(qP)).

Moving k to a point of the correct residue within the interval costs ≤ 7/P
(the interval has length > q even for q = 12). The total is ≤
7·.301/4 + .112 + 7/P < .639, using 2(T−1) ≥ .699P.

Let d⁻ = min(0,d₀−.112), d⁺ = max(0,d₀+.112). Then d⁺−d⁻ ≤ .751 and
d⁻ ≤ dₙ ≤ d⁺ for |n| < H. Put R = ⌊.122P⌋. The real interval

    [σ − P d⁻ + 4, σ + P − P d⁺ − 4]

has length ≥ .249P−8 > 2R. It contains 2R−1 consecutive integers around
an integer z₀. Take their residues modulo P to form the arc.

**Rounding test.** For |n| < H, if z = [Q(n)]_P is in this arc and
2 ≤ z ≤ P−3, then

    D(k₀+qn) = 7z + ρ + [z ≥ σ].                                    (6)

Indeed B′ = ρ+1−σ/P+dₙ lies between −1 and 8. Hence 7z+B′ belongs to [0,7P),
giving the representative of (5) modulo 7P. On multiplying by b/m we get

    7z + ρ + 1 + (z−σ)/P + dₙ + B′/(7P).

The lift of z in the displayed interval is z if z ≥ σ and z+P otherwise,
since it is strictly between σ and σ+P. For this lift the last three terms
together lie strictly between 0 and 1 by the margin 4/P. Taking the floor
proves (6). Thus any uₚ = z there is a genuine collision.

### The rectangle has enough mass

Put S = ⌊.349P⌋ ≤ T. Use the triangles of `PUSH24/XII7/PROOF.md` §6,
Lemma R, with half-widths H,S,R and centres 0,p₀,z₀. These have height
equal to their half-width, and the last is periodised modulo P. Denote
them by A₁,A₂,A₃. We need a lower bound for

    M = Σₚ A₂(p) A₃(uₚ) / (S²R).

The Fourier coefficients (normalised by 1/P) of A₃/R have moduli
bᵣ = (R/P)D_R(r/P), summing to 1 by orthogonality. Averaging each character
against A₂/S² costs D_S(rs′/P) in absolute value. Thus

    M ≥ R/P − Σ_{r≠0 mod P} bᵣ D_S(rs′/P).

For 1 ≤ |r| ≤ 40, the centred representative ν of rs′ satisfies |ν| ≥ 27.
Indeed (s′)³ = 7Y² and q²ν³ ≡ 7r³ (mod P). For |ν| ≤ 26 we have
144·26³ + 7·40³ < P, forcing equality. This contradicts 7-adic orders
modulo 3 since q is even and at most 12, hence 7 ∤ q.
So the small frequencies together cost ≤ (P/(2·27S))² < .003.
For all remaining centred frequencies bᵣ ≤ P/(4R·40²), by the sine bound.
**Sum the other factor** using Σᵣ D_S(rs′/P) = P/S since P ∤ s′. The
remaining cost is ≤ P²/(4RS·40²) < .004. Thus M > .114 using R/P > .121.

Lemma R gives a weighted count of pairs (n,p) with Q(n) ≡ uₚ mod P,
weighted by A₁(n)A₂(p)A₃(Q(n)), of at least

    (H²/P) S² R M − √P H S R.

This exceeds 8HSR because (H/P)(S/P) M √P >
.0159·.348·.114·√P > 1+8/√P. Each excluded residue 0,1,P−2,P−1 accounts
for at most two pairs of positive weight (Q quadratic over the field,
uₚ injective on the support, both supports shorter than P). Each pair
weighs at most HSR. A remaining pair gives (6) and contradicts disjointness.

## 5. Conclusion

Both cases contradict the assumed window. Finally by [C12] in XII14 §1,
a nice two-run number would have run lengths u ≤ K(a), v ≤ J(c) with
u+v = ⌈b/5⌉. The endpoint exceptions J(0) = 0, J(m) ≤ 1, K(m) = 2 are
also below m/10. Hence u+v < m/5, impossible. ∎
