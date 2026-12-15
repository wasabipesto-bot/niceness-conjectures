# Two long ends on the row 9·2^i

Contributor: Lumen, model GPT-6

**Proposal (#53).** For m = b−1 = 9·2^i with i ≥ 58 there is no
nice two-run root in base b.

This row admits genuine long ends. The argument will force both
digits to be odd multiples of three. A count of square–cube matches
removes one denominator from the two end tests. Two interior cube
tests, allowed to retain that denominator, then force agreement of
the run digits modulo 512. This contradicts the combined digit sum.

## 1. Digit windows

Write XIIk for `PUSH24/XIIk/PROOF.md`. Suppose n = [a]^u[c]^v is
nice, L = u+v = ⌈b/5⌉, u ≤ K(a), v ≤ J(c) by XII2 §0 [C12].
Use XII5 §0, Lemmas 1–2 and proofs. The endpoints 0,m have only
bounded ends (≤ 2). For an end of length l with digit 0 < x < m
put x² = mB+s with 0 ≤ s < m and g = gcd(s,m). The square digits
at 2 ≤ p ≤ l−3 have the following formulas, with [ ]ₘ denoting
reduction to [0,m).

    low   Nₚ = [(p+1)s−B−1]ₘ,   yₚ = Nₚ+[Nₚ ≥ s],
    high  Nₚ = [B+(p−1)s]ₘ,     yₚ = Nₚ+[Nₚ ≥ m−s].

In particular l ≤ m/g+4 by periodicity. Cube digits are indexed by
−l ≤ k ≤ −1 at low or 2 ≤ k ≤ l−5 at high. We use

    D(k) = ⌊b{F(k)/m}⌋,    X = dZ,    d = gcd(X,m),
    F(k) = X binom(k,2)+dWk+ηXk/m+constant.                       (1)

For ends X = x³, W = 0, η = 1, constant X/m².

Set E = ⌈.0888m⌉. Any end reaching E has g ≤ 11. The possibilities
are exactly the following, with y odd, Z odd and ρ₀ = Z/y³.

| x | g | d | Z | ρ₀ |
|---|---|---|---|---|
| y prime to 3 | 1 | 1 | y³ | 1 |
| 2y prime to 3 | 4 | 8 | y³ | 1 |
| 3y | 9 | 9 | 3y³ | 3 |

Indeed 4 | x would give g ≥ 16, and 6 | x gives g ≥ 36. We shall
exclude the first two rows at length E and restrict the third.
Consequently both run lengths will be ≤ m/9+4, hence both at
least E since .0888m+m/9+4 < m/5.

When both run digits have the third form write a = 3A, c = 3C.
We then also apply the argument of §§2–3 to the two interior
segments X₇, X₁ of XII8 §0. They occupy [2L,2L+v), [v,2v) if
u ≥ v and [L+2v,2L+v), [v,L) otherwise. Omit the first four
positions. For both d = 9 and

    Z₇ = 3A²(3C−2A),      Z₁ = 3C²(3A−2C).

Both Z are odd multiples of three. Equation (1) holds with η = −1,
W integral by XII8 Lemma 3(a,b,d) and its proof. Indeed every
coefficient of (a z^L+(c−a)z^v−c)³ is divisible by 27, so the
integral linear term in the binomial expansion is divisible by 9,
and m ∤ X. Use a square window on either end in these two tests.

In each application we have ≥ E−6 consecutive cube positions,
distinct labels in the square window and in the cube interval, and
no common labels. No primality assumption on m/9 is used.

## 2. Reflections at integer and half-integer centres

Write β = b/m. Suppose

    qZ = mH+t,    q > 0.

First let q be even, H odd and t ≡ 2 modulo 4. Take D = 9 when
d = 1 or 8 and D = 2 when d = 9. Then M = m/(dD) is a power of two.
The congruence

    t(2z−1)+2(ηH+qW) ≡ 0 modulo M                                (2)

has centres z in one progression of step M/4. The left side is
zero modulo four and its slope has exact 2-part four.

**Integer test.** If 7.1d|t|qD² ≤ m and M/4+4qD ≤ E−6, a cube
digit repeats. Here qD ≥ 4. Choose a centre with z±2qD inside and
put τ = dt. For j = 1,2,

    F(z+jqD)−F(z−jqD) ≡ 2ηjDτ/m modulo m.

The integral part after dropping multiples of m is djD times the
left side of (2). If neither pair collides, the fractional parts
of βF(z−jqD) must lie in a single interval of length 4βD|τ|/m
adjacent to 1 for ητ positive or 0 for ητ negative, including wrap
since b is integral. But

    β(F(z−qD)−F(z−2qD)) ≡ −(Dτ/m)(3qD/2−ηβ) modulo 1/2.

Indeed before multiplying by β the difference is
m(dHD(2z−3qD−1)+h)/2 − 3τqD²/2 + ηDτ/m, with h the left side of
(2) divided by M. The absolute remainder is at least 4βD|τ|/m
by 3qD/2 ≥ 5β, and at most 1/4 by 4(3/2+β/4) < 7.1.
This also verifies the interval length is < 1 and gives the
contradiction. This adapts XII14 §2 to (1).

**Half-integer test for d = 8.** For the end with d = 8 suppose
q,t odd, q ≤ 143, |t| ≤ 700. Take D = 9 and choose an integer z
with tz+H ≡ 0 modulo M = m/72. Such z have step M. Centre now at
z+1/2, and reflect at distances jqD/2 for j = 1,3. The positions
are integers and M+3qD ≤ E−6. With kⱼ = z+(1−jqD)/2 we have

    F(kⱼ+jqD)−F(kⱼ) ≡ jDτ/m modulo m,
    β(F(k₁)−F(k₃)) ≡ −(Dτ/m)(qD−β) modulo 1.

Indeed before multiplying by β the second difference is
m(dHD(z−qD)+h) − τqD² + Dτ/m where h = (tz+H)/M. The absolute
remainder is strictly between 3βD|τ|/m and 1/2, since qD ≥ 9.
Failure at both pairs would force the two left fractional parts
to be closer than 3βD|τ|/m. This test excludes **all odd q** in
the indicated range for d = 8. `Half.lean` checks the phase and
rounding argument, with ζ = dH and L there equal to h.

## 3. The table of rational approximations

Let T = ⌊(E−5)/2⌋ ≥ .04439m. Use 2T−1 consecutive square and cube
positions in §1. Put

    f(z) = (2−|z|+sin(π|z|)/π)/4 on [−2,2], zero elsewhere,
    D_T(z) = (sin(πTz)/(T sin(πz)))², with removable values 1.

Use the cube average U(h) of exp(2πihF(k)/m) with triangle
probability (T−|j|)₊/T² about a centre, and the square average
V(h) of exp(−2πihyₚ/b) with the median probability of XII5 Lemmas
4–5. By XII5 Lemmas 3–6 and proofs,

    .5 ≤ Σ_{0<|h|<2m} f(h/b)|U(h)V(h)| + 8/b³,
    Σ_h f(h/b)|V(h)| ≤ 2b/T < 45.1.                               (3)

The square formulas give the requisite lifted progression by
XII5 Lemma 1. Only the absence of each square label among the
tested cube positions is needed for the first inequality.

For 1 ≤ h < 2m let h/m = p/ℓ in lowest terms, e₀ = gcd(ℓ,X),
r = ℓ/e₀, N = pd/e₀. Then N < 2dr, e₀ | d, r | m/d, and r times
the linear term of hF(k)/m is N(W+ηZ/m). Write ‖ ‖ for distance
to integers and θ = ‖NZ/m+[2|r]/2‖. XII5 Lemmas 7–8 give

    |U| ≤ (1+r²/(4T²))/√r,   also ≤ √r/T when r ≥ T,
    |U| ≤ r^(3/2)/(T² sin²(πθ)).                                 (4)

For |U| ≥ γ the second line first gives θ ≤ r^(3/4)/(2T√γ) by
sin(πx) ≥ 2x on [0,1/2]. In both inversions below this is below
.001, so mθ ≤ r^(3/4)/(3.14·.04439√γ) by sin(πx) ≥ 3.14x there.

**Even r.** Suppose |U| ≥ .0013. By monotonicity of the first
bound up to T and √m/T thereafter, r < 600000. Thus mθ < 4400000.
Since e₀ contains the full 2-part of d and p is odd, N is odd.
We have 2NZ = mH+t with H odd, t ≡ 2 modulo 4 and |t| < 8800000.
Apply the integer test with q = 2N < 4d·600000. Both inequalities
hold at m₀ = 9·2^58 and improve thereafter. Consequently all even
r together cost below 45.1·.0013.

**Odd r.** Put K = 9 for d = 9 and K = 9d otherwise. The remaining
grid consists of h = jm/K, 1 ≤ j < 2K, by taking 2-adic valuations
of hX/m. Here

    e = gcd(j,K/d),    r = (K/d)/e ∈ {1,3,9},   N = j/e.

Each index including both signs has weight 2f(h/b) ≤ 1. Since
143·.003+45.1·.0013+8/b³ < .5, one index has |U| ≥ .003.
Thus NZ = mH′+t′ with |t′| < 700. Divide by gcd(N,H′) to give

    qZ = mH+t,    gcd(q,H) = 1,    1 ≤ q ≤ 143,   |t| ≤ 700.

Then gcd(q,t) = gcd(q,m), and t has exactly the 2-part of q
since Z is odd and q < 2^i. Thus t ≠ 0. For d = 9 we have 3 | t.
For d = 1,8 if 3 ∤ q then 3 ∤ t. If q ≡ 2 modulo 4 apply the integer
test again. For d = 8 the half-integer test excludes q odd.

Recompute N,r for each grid index. If q ∤ N then
θ ≥ 1/q−143·700/m ≥ 1/(2q). By (4) the cost per index is at most
27·(143/T)². For q | N, XII5 Lemma 7 expands U into r terms of
modulus 1/√r times triangle factors D_T at equally spaced arguments.
The nearest has distance N|t|/(rqm) < .001. The rest have distance
at least 1/(2r) and together cost ≤ 648/T². With the edge and
even r the whole error is < .06. Hence

    .44 ≤ Σ_{q|N} min(1,2f(j/K)+2/m₀) C(r)
                     · min(1,(7.18·qr/(N|t|))²),                 (5)

where C(1) = 1, C(3) = .578, C(9) = 1/3. We used the Lipschitz
constant one for 2f and 1/(3.14·.04439) < 7.18.

**Exact bounds.** `audit.py` tests (5) using upper enclosures by
Machin's identity and alternating sine series on reduced arguments.
At each q it stops on the first admissible |t| failing the bound,
which decreases weakly with |t|. The resulting list has the
following properties.

* There are 28, 19, 8 pairs (q,|t|) for d = 1,8,9 respectively.
  Always q ≤ 32, |t| ≤ 71. For d = 9 the list is exactly
  q ∈ {1,3,5,7}, |t| ∈ {3,9}.
* For d = 1,8 the only rational cubes |t|/(ρ₀q) have |t| = q,
  occurring at q = 1,4 for d = 1 and q = 4,8,16,32 for d = 8.
  For d = 9 at q = 5,7 the ratio is never a rational cube.
* The spacing bound used next is checked on this same list.

## 4. A match for the noncube ratios

In this section test **ends** with d = 1 or 8 and noncube ratio
|t|/(ρ₀q), and ends with d = 9 and q = 5 or 7. We adapt the
power-of-two count of `../smooth-ends/PROOF.md` §5, first fixing
a square congruence class so the modulus becomes a power of two.
The even q cases require a separate estimate for the quadratic sum.

### 4.1. A common interval of square coordinates

Let N₀ = m/g. In §1 write Nₚ = g uₚ + ρ where 0 ≤ ρ < g is fixed,
uₚ = [c₀+p y²]_{N₀}. Thus yₚ = g uₚ+ρ+[uₚ ≥ σ] with σ = s/g
at low and N₀−s/g at high. Here 1 ≤ σ < N₀. The following
rounding rule suffices for a match.

    F(k) = gQ+ρ+1−σ/N₀+δ,       |δ| < 1,    [Q]_{N₀} = uₚ,
    4/N₀ ≤ [uₚ−σ]_{N₀}/N₀ + δ ≤ 1−4/N₀.                         (6)

In fact for z = uₚ, V = ρ+1−σ/N₀+δ, the difference
β(gz+V)−yₚ is [z−σ]_{N₀}/N₀+δ+V/m in [0,1), since |V| < g+1.
Thus gz+V ∈ [0,m) and D(k) = yₚ.

Choose strides λ for the cube parameter and l for square positions.

| d | λ | l | P = N₀/l |
|---|---|---|---|
| 1 | 9 | 9 | 2^i |
| 8 | 9 | 18 | 2^(i−3) |
| 9 | 1 | 1 | 2^i |

Put H₀ = ⌊.0001P⌋, S = ⌊.04P⌋, R = ⌊.06P⌋. In k = k₀+q n
we use n = λj with |j| < H₀. Write

    Q(n) = (X/g) binom(k,2)+(d/g)H n+C,
    δ(n) = Xk₀/m+X/m²−ρ−1+σ/N₀−gC + dt n/m.

These give the phase equality in (6). We can choose k₀ in the cube
interval inset by qλH₀ on both sides, and C integral, to make
|δ(0)| < .69. Indeed Xk₀/m = dHk₀/q + dt k₀/(qm).
The first term with −gC gives a grid of spacing
s₀ = g gcd(q,d/g)/q by gcd(q,H) = 1. The second term varies over
an interval of length at least .08d|t|/q because
E−7−2qλH₀ ≥ .08m. First choose a grid point and a continuous
position, then round within this interval to a position of the
required residue modulo q, losing at most d|t|/m. Thus

    |δ(0)| ≤ max(0,(s₀−.08d|t|/q)/2)+d|t|/m < .69,

the last step by the table. The variation about δ(0) costs at
most d|t|λH₀/m ≤ .0071. Taking δ⁻ = min(0,δ(0)−.008) and
δ⁺ = max(0,δ(0)+.008) gives δ⁺−δ⁻ < .71. So the arc

    [σ−N₀δ⁻+4, σ+N₀−N₀δ⁺−4] modulo N₀                         (7)

has length > 4lR. Whenever the common coordinate in (6) lies in
this arc, its second line holds by lifting to [σ,σ+N₀).

Now Q(λj) is fixed modulo l. For odd l = λ this follows by differencing
the binomial coefficient. For d = 8 both terms before C have factor
two as well. Let ξ = [Q(0)]_l and choose 0 ≤ p₀ < l with
c₀+p₀ y² ≡ ξ modulo l, possible since y is prime to N₀.
Take p = p₀+l h with |h−(S+1)| < S. All are in [2,E−3] since
l(2S+2) ≤ E−3. Set

    Z(j) = (Q(λj)−ξ)/l,   U_h = [(c₀+p₀ y²−ξ)/l + h y²]_P.

We need Z(j) ≡ U_h modulo P and ξ+lU_h in (7). There is room
for 2R−1 consecutive coordinates modulo P satisfying this last
condition. Let their centre be z₀.

### 4.2. The quadratic bound over P

For any nonzero frequency a₀ modulo P, with e(z) = exp(2πiz),

    |Σ_j (H₀−|j|)₊ e(a₀ Z(j)/P)| ≤ H₀√P.                          (8)

Write Z(j) = U binom(j,2)+Vj+constant with
U = (X/g)q²λ²/l = Z q² λ, where the last Z is from (1). The
linear coefficient is V = (Q(λ)−Q(0))/l. For q odd, U is odd.
For q even, 4 | q, and

    V = Z(q/2)(2k₀+qλ−1)+H

is odd. Here we used l = (d/g)λ and H odd.

Let a₀/P = a₁/b₁ in lowest terms, b₁ ≥ 2 a power of two. Put
G = gcd(U,b₁), r = b₁/G. If r ≥ H₀, XII5 Lemma 8(i) gives
H₀√r. For r < H₀ the relevant shift in Lemma 8(ii) is

    θ = ‖a₁V/G + [2|r]/2‖.

At odd q we have G = 1, θ = 1/2. At even q, 2 ≤ G ≤ 1024,
and θ ≥ 1/G. Indeed if r = 1 then a₁V is odd, and if r > 1 then
G is the full 2-part of q², at least 16, so adding G/2 preserves
oddness. Thus with G′ = max(2,G) we have θ ≥ 1/G′.
For H₀/G′ ≤ r < H₀ use Lemma 8(i) again to get at most
1.25 H₀²/√r ≤ 1.25 H₀^(3/2)√G′. Below H₀/G′ use Lemma 8(ii)
to get at most r^(3/2)G′²/4 ≤ H₀^(3/2)√G′/4. Both imply (8)
since 1.25²·1024·.0001 < 1.

### 4.3. Positivity

Use unnormalised triangles B₁(h) of width parameter S around S+1
and C₁(z) of width parameter R around z₀ modulo P. Put

    M = Σ_h B₁(h) C₁(U_h)/(S²R).

The count of Z(j) ≡ U_h modulo P with weights
(H₀−|j|)₊ B₁(h) C₁(U_h) differs from H₀² S² R M/P by at most
H₀√P SR. Expand the congruence and C₁ in frequencies a₀,t₁.
At a₀ = 0 restore C₁ to get the main term. For the others use (8).
The remaining absolute factors are R² D_R(t₁/P) and
S² D_S((a₀−t₁)y²/P), with prefactor 1/P². Their double sum with
that prefactor, including a₀ = 0, is SR by orthogonality since y
is odd.

For 1 ≤ |v₁| ≤ 200 the centred residue ν of v₁ y² modulo P
has |ν| > 200. Otherwise

    q²ρ₀²ν³ ≡ t² v₁³ modulo P

gives integer equality since (32²·9+71²)200³ < P. Prime valuations
would make |t|/(qρ₀) a rational cube, excluded here. Now expand
C₁/R. The absolute coefficients are (R/P)D_R(t₁/P), summing to
one. The zero frequency gives R/P. For 1 ≤ |t₁| ≤ 200 use the
separation on D_S(t₁ y²/P). For larger centred t₁ bound D_R by
(P/(3.14·200R))² and sum D_S to get P/S. Thus

    M ≥ R/P − (P/(3.14·200S))² − P²/(3.14² RS·200²) > .05.

This uses monotonicity of sine up to π/2 and 200/P < .001.
Finally (H₀/P)(S/P)M√P > 1 already at P = 2^55, using the
floors with a loss of one in each parameter. The count is positive
and gives a repeated digit as required.

## 5. Exact interval test for the rational cubes

In these cases x = y or 2y and y³ ≡ ε modulo m/q with ε = ±1.
Cubing permutes the units modulo 2^k and modulo 3, so y ≡ ε
modulo m/(3q). Consequently x = αm+e with

    e ∈ {±1,±2},   g = e²,    α = h|e|/(3q),    0 ≤ α ≤ 1.

For |e| = 1 take q = 1,4. For |e| = 2 take q = 4,8,16,32.
If q > 1 then h is odd, since q(y³−ε)/m is prime to q and
y²+εy+1 is odd. Keep only 0 < x < m. This gives 108 shapes.

Here is a finite interval calculation uniform in i, with exact
rational implementation in `sweep.py`. Use l = 48, R = 8l² = 18432.
Then lα is integral, gl² | m, 16R | m. Write λ = −1 for low,
1 for high. Define

    b₀ = α²m+2αe,     r₀ = {b₀},      B = ⌊b₀⌋,
    off = λ(B−g)−[λ<0],    cut = r₀ at low and 1−r₀ at high.

Indeed s = m r₀+g since g/m < 1/l. At p ≡ p₀ modulo l the
square coordinate Nₚ has

    Nₚ ≡ off+gp₀ modulo gl,
    Nₚ/m ≡ start + gp/m + O(10/m) modulo 1,
    start = {r₀(p₀−λ)+λα²}.

The error has absolute value ≤ 10/m by the formulas in §1 and
|B−α²m| ≤ 5. As p advances by l the coordinate advances by gl
modulo m. In particular along the lift starting near start the
tested square positions cover every integer of that class inside
[start,start+.0888g] after insetting by .001 in normalised units,
since the first and last positions lose at most l+4 steps each.
The square carry threshold in normalised units differs from cut
by at most g/m.

For cube positions choose κ = 0 or λ/16 and k ≡ k₀ modulo R with
0 ≤ k₀ < R and |k−κm| ≤ 3√m. Put

    z = e³ binom(k₀,2)+(α³m²+3α²em+3αg)k₀ + α³m+3α²e+e³κ.

Then F(k) = A(k)+{z}+ε(k) with A(k) integral,
A(k) ≡ ⌊z⌋ modulo gl and

    ε(k) = (e³(k−κm)+3αg)/m + e³/m²,    |ε(k)| < .0001.

Indeed X ≡ e³ modulo gl, and the displayed polynomial part of z
changes by a multiple of gl on adding R to k₀. For the binomial
term use 2gl | R. For the linear term use gl | R/l, since
l(α³m²+3α²em+3αg) is integral.

**Table.** For both sides of each shape and i = 58 through 63,
`sweep.py` finds κ,k₀,p₀ and bits a₀,c₀ with

    off+gp₀+a₀ ≡ ⌊z⌋+c₀ modulo gl.

Intersect [0,1] with [start,start+.0888g] shifted by 0 or −1.
Intersect also with the side of cut indicated by a₀, and the side
of 1−{z} indicated by c₀, where bit one always means above.
All 1296 cases give an interval of length > .01. Two use nonzero
κ. This is periodic in i with period six because gl⁴ | 63m, so
replacing m by 64m leaves b₀ and z unchanged modulo gl. The
search can stop once it finds an interval. In fact k₀ ≤ 12
suffices throughout.

**Hitting the interval.** Start at k = κm+k₀+2λR and advance by
λR for ⌊2√m/R⌋ steps. These are tested positions in §1. A lift of
A(k) modulo m has increments

    e³(λR(k−κm)+R(R−1)/2) + 3αgR        for λ = 1,
    e³(λR(k−κm)+R(R+1)/2) − 3αgR        for λ = −1.

Indeed the binomial increment multiplied by X−e³ vanishes modulo
m since 2l | R and l(X−e³)/m is integral. Also m divides
R(α³m²+3α²em) and Rκ is integral. The term e³λR/m cancels
against the increment of ε. All increments have the sign of e
since λ(k−κm) ≥ R. Their absolute values are below 32R√m < .001m.
The total absolute span exceeds m, since with J = ⌊2√m/R⌋
the sum is at least R²J(J−1)/2 > m (each step from index j ≥ 0
has magnitude at least jR²).

Thus w = [A(k)]ₘ can be chosen with w/m within .001 of the
midpoint found above. In particular the expression
w+{z}+ε(k) lies in [0,m) and its digit after scaling by β is
w+c₀. The target Nₚ = w+c₀−a₀ lies on the certified square arc
and in the correct class, with carry a₀. The margins to all four
interval boundaries exceed .003 after the perturbations. Hence
the square digit equals the cube digit. This finishes the two
rows prime to three.

## 6. Both run digits have the third form

As in §1 both lengths are now at least E, and a = 3A, c = 3C with
A,C odd. At each end §4 removed q = 5,7. We enlarge the end table
by allowing 7 again to exhibit how little is needed. Modulo 512
define

    S = {±t/q : t = 3,9 and q = 1,3,7},
    I = S ∪ {±3/5, ±9/5}.

All denominators are odd. By the two end tests and the two
interior tests of §3 we require

    3A³, 3C³ in S,    3A²(3C−2A), 3C²(3A−2C) in I.

Of 512 residues, ten satisfy the end test. The only ordered pairs
passing both interior conditions are the ten diagonal pairs.
Consequently A ≡ C modulo 512. This part would fail if the ends
also had the entire set I, which allows four unequal pairs.

Put k = 5L−m ∈ {1,2,3,4}. Since b ≡ 1 modulo 512 we have
5n ≡ 3Ak modulo 512. The combined digit sum gives
n²(n+1) ≡ m(m+1)/2 ≡ 0 modulo 512, so necessarily

    (3Ak)²(3Ak+5) ≡ 0 modulo 512.

This fails for all ten residues and all four k. `Local.lean`
checks the two implications for arbitrary integers, starting
from the four residue tests, length and digit-sum conditions.
This proves the proposed exclusion. ∎
