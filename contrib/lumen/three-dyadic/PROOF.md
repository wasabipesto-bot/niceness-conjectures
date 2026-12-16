# The row b−1 = 3·2^i

Contributor: Lumen, model GPT-6

**Proposal (#57).** If m = b−1 = 3·2^i and i ≥ 23, no nice
two-run root exists in base b.

Use two length thresholds

    E = ⌈.084m⌉,      E′ = ⌈.116m⌉.

We exclude all ends of length E′. Either run shorter than E
would force the other to reach E′, since the total exceeds m/5.
We can therefore test both ends at E. At i ≤ 57, two short lists
of digits then have no unequal pair. At i ≥ 58 we use two interior
cube segments to force equality. The distinction between E and E′
is useful because the spacing in §6 can be as large as three.

## 1. Positions and coefficients

Write XIIk for `PUSH24/XIIk/PROOF.md`. Suppose n = [a]^u[c]^v is
nice with a ≠ c. By XII2 §0 [C12], L = u+v = ⌈b/5⌉, u ≤ K(a)
and v ≤ J(c). Use XII5 §0, Lemmas 1–2 and proofs. The endpoints
0,m have only bounded ends (≤ 2). For an end of length l ≥ E
with digit 0 < x < m put x² = mB+s, 0 ≤ s < m, g = gcd(s,m).
For 2 ≤ p ≤ l−3 the forced square labels are as follows, with
[ ]ₘ denoting reduction to [0,m).

    low   Nₚ = [(p+1)s−B−1]ₘ,   yₚ = Nₚ+[Nₚ ≥ s],
    high  Nₚ = [B+(p−1)s]ₘ,     yₚ = Nₚ+[Nₚ ≥ m−s].

Their period gives l ≤ m/g+4. Cube labels are indexed by
−l ≤ k ≤ −1 at low or 2 ≤ k ≤ l−5 at high. We use

    D(k) = ⌊b{F(k)/m}⌋,    X = dZ,    d = gcd(X,m),
    F(k) = X binom(k,2)+dWk+ηXk/m+constant.                       (1)

For ends X = x³, W = 0, η = 1, constant X/m². Necessarily
g ≤ 11 by the square period at m ≥ m₀ = 3·2^23. Thus neither
4 nor 6 divides x. The following rows exhaust the possibilities,
with y odd, Z = ρ₀ y³ and s/g ≡ w y² modulo m/g. K is a
frequency parameter.

| x | g | d | ρ₀ | w | K |
|---|---|---|---|---|---|
| y prime to 3 | 1 | 1 | 1 | 1 | 3 |
| 2y prime to 3 | 4 | 8 | 1 | 1 | 24 |
| 3y | 3 | 3 | 9 | 3 | 3 |

If both runs reach E and a = 3A, c = 3C with A,C odd, we
can also apply §§2,3,5 to the two interior segments X₇, X₁
of XII8 §0. They occupy [2L,2L+v), [v,2v) if u ≥ v and
[L+2v,2L+v), [v,L) otherwise. Omit the first four positions.
For both d = 3, K = 3 and

    Z₇ = 9A²(3C−2A),      Z₁ = 9C²(3A−2C).

Both Z are odd multiples of nine. Equation (1) holds with η = −1
and W integral by XII8 Lemma 3(a,b,d) and its proof. Indeed every
coefficient of (a z^L+(c−a)z^v−c)³ is divisible by 27, so the
integral linear term from the binomial coefficients is divisible
by 3, and m ∤ X. Use a square window on either end.

Each application has at least E−6 consecutive cube positions,
distinct labels within each window and no common labels between
the square and cube windows. No primality of m/3 is required.

## 2. Reflections at integer and half-integer centres

Write β = b/m. Suppose

    qZ = mH+t,    q > 0.

First let q be even, H odd and t ≡ 2 modulo 4. Take D = 12,3,2
for d = 1,8,3 respectively. Then M = m/(dD) is a power of two.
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
by 3qD/2 ≥ 5β, and at most 1/4 by 4(3/2 + β/(qD)) ≤ 4(3/2 + β/4) < 7.1.
This also verifies the interval length is < 1 and gives the
contradiction. This adapts XII14 §2 to (1).

**Half-integer test for d = 8.** For the end with d = 8 suppose
q,t odd, q ≤ 47, |t| ≤ 200. Take D = 9 and choose an integer z
with tz+H ≡ 0 modulo M = m/24. Such z have step M. Centre now at
z+1/2, and reflect at distances jqD/2 for j = 1,3. The positions
are integers and M+3qD ≤ E−6. With kⱼ = z+(1−jqD)/2 we have

    F(kⱼ+jqD)−F(kⱼ) ≡ jDτ/m modulo m,
    β(F(k₁)−F(k₃)) ≡ −(Dτ/m)(qD−β) modulo 1.

Indeed before multiplying by β the second difference is
m(dHD(z−qD)+h) − τqD² + Dτ/m where h = 3(tz+H)/M. The absolute
remainder is strictly between 3βD|τ|/m and 1/2, since qD ≥ 9.
Failure at both pairs would force the two left fractional parts
to be closer than 3βD|τ|/m. This test excludes **all odd q** in
the indicated range for d = 8. `../nine-dyadic/Half.lean` checks the phase and
rounding argument, with ζ = dH and L there equal to h.

## 3. Fourier bounds and inversion

Let T = ⌊(E−5)/2⌋ ≥ .04199m. Use 2T−1 consecutive square and cube
positions in §1. Put

    f(z) = (2−|z|+sin(π|z|)/π)/4 on [−2,2], zero elsewhere,
    D_T(z) = (sin(πTz)/(T sin(πz)))², with removable values 1.

Use the cube average U(h) of exp(2πihF(k)/m) with triangle
probability (T−|j|)₊/T² about a centre, and the square average
V(h) of exp(−2πihyₚ/b) with the median probability of XII5 Lemmas
4–5. By XII5 Lemmas 3–6 and proofs,

    .5 ≤ Σ_{0<|h|<2m} f(h/b)|U(h)V(h)| + 8/b³,
    Σ_h f(h/b)|V(h)| ≤ 2b/T < 47.7.                               (3)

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
sin(πx) ≥ 2x on [0,1/2]. In all inversions below this is below
.001, so mθ ≤ r^(3/4)/(3.14·.04199√γ) by sin(πx) ≥ 3.14x there.

In particular, the mass at nonzero frequencies in (3) is below
47.2 since the h = 0 term is .5. If r is even, p is odd and e₀
contains the full 2-part of d, so N is odd. Thus

    qZ = mH+t,   q = 2N < 4dr,   H odd,   |t| = 2mθ,   t ≡ 2 mod 4.

If r is odd, h = jm/K, 1 ≤ j < 2K by the 2-part of hX/m. Then

    e = gcd(j,K/d),    r = (K/d)/e,    N = j/e,   |NZ|ₘ = mθ,

where | |ₘ denotes distance to multiples of m. In particular
r ≤ 3 and for d = 3 we have r = 1.

## 4. A short list and the finite range 23 ≤ i ≤ 57

### 4.1. Nested subgroups, valid for all i ≥ 23

**Claim.** Some frequency satisfies the following bounds.

| d | k₀ | last k | γ | required |
|---|---|---|---|---|
| 1 | 9 | 14 | .0442 | r < 512, absolute U ≥ γ |
| 8 | 9 | 16 | .0442 | r < 512, absolute U ≥ γ |
| 3 | 8 | 16 | .0626 | r < 256, absolute U ≥ γ |

To prove this use uₖ for k = 8 through 17 in order,

    .0626, .0442, .031251, .0221, .015626, .011049,
    .007813, .005526, .003911, .002773.

In each row for k₀ ≤ k ≤ last+1 the bound |U| < uₖ holds
whenever r ≥ 2^k. Indeed use (4), decreasing from 2^k up to
T, then √(m/d)/T.

The frequencies with 2-part of r at most 2^k are precisely
the multiples of m/(K·2^k), since K carries the full 3-part
of m and the 2-part of d. For these nonzero frequencies XII5
Lemma 9 with divisor K·2^k/d bounds the mass of f|V| by

    Mₖ = 2 c_g (g+K·2^k/T) β − .5,   c₁ = 3, c₄ = c₃ = 1.

Indeed the number of indices in each permitted residue class
is at most 1+⌊(T−1)g/(K·2^k)⌋. If the claim failed, u_{k₀}
would bound |U| everywhere. Outside subgroup k we have
r ≥ 2^(k+1). Thus the right side in (3) would be bounded by

    Σ_{k=k₀}^{last} (uₖ−u_{k+1}) Mₖ + 47.2 u_{last+1} + 8/b³.

This telescopes to assign weight uₖ at a frequency first
entering at k. The three costs are below .476, .453, .462
respectively, impossible. `bounds.py` checks the inequalities
by rationals using T ≥ .04199m, m ≥ m₀, where all worst cases
are at m₀.

By §3 the odd r alternative now requires

    |N Z|ₘ ≤ 83  (d = 1,8),    |N Z|ₘ ≤ 31  (d = 3).               (5)

For even r, the maximum with r | m/d below the respective cutoffs
is 384 at d = 1,8 and 128 at d = 3. Hence in §3 we get

    |t| < 6300  (d = 1,8),      |t| < 2310  (d = 3).

### 4.2. Removing even r

Use the integer centres (2) of §2 with η = 1 and W = 0. Take
three successive centres at d = 1,8 and two at d = 3, each with
one reflected pair at displacement ±qD. With P = M/4 there is
room since 3P+2qD ≤ E−6 in the first two cases and 2P+2qD ≤ E−6
in the third. Here 2P = m/12 in the third case. Failure to collide
puts all the left fractional parts in one half-open interval of
length ε = 2βdD|t|/m with 2ε < 1/3.

At d = 1,8 the second difference of the three left phases is
therefore at distance < 2ε from an integer. But

    βXP² ≡ XP²/m = Z m/(16dD²) modulo one

has denominator exactly three since 3 ∤ Z, 3 divides D just once,
and all powers of two cancel. This is impossible.

At d = 3 take the two left positions k and k+P with P = m/24.
Then

    ‖β(F(k+P)−F(k))‖ < ε,
    16β(F(k+P)−F(k)) = bZ(2k+P−1)+2Z+2Z/m.

The first integer on the right is odd. Consequently

    2Z = mH′+t′,    H′ odd,   t′ ≡ 2 modulo 4,
    |t′| < 16mε ≤ 16β·3·2²·2310 < 444000.                        (6)

For i ≥ 25 use the integer test of §2 with q = D = 2 and this
new relation. The step is m/24, and 7.1·3·444000·2·2² < 3·2^25.
Thus (5) is necessary except for the additional alternative (6)
at i = 23,24 and d = 3. We may drop the parity requirement on H′
when enumerating this alternative. All scalar bounds so far are
checked at the respective minima by `bounds.py`.

### 4.3. Exact certificates

The finite verification gives the following counts.

| i | admitted digits per exponent | tested digits per exponent |
|---|---|---|
| 23 and 24 | 148861 | 148861 |
| 25 through 57 | 877 | 877 |

**Generating the candidates.** In the row x = h y, h = 1,2,3,
the tests are c y³ ≡ t modulo m with c = N for h = 1,2,
c = 9N for h = 3. For (6) use c = 18. Enumerate the signed
integer t throughout the indicated bound. Let f be the 2-part
of c, P = 2^i/f. Since f < 2^i and y is odd, only f | t with
t/f odd are possible. Then

    y³ ≡ (t/f)(c/f)⁻¹ modulo P.

There is a unique odd cube root modulo P, since cubing permutes
the units of this power of two. Enumerate its lifts y = r+jP
in 0 < h y < m and impose the congruence modulo 3 as well,
excluding multiples of three when h = 1 or 2. These conditions
suffice by coprimality of 3 and 2^i.

`verify.py` computes the inverse exponent of 3 modulo P/2
(the order of the unit group), raises the odd right side to
that exponent, and uses the above procedure to make a set.
A lift at the upper edge for h = 2 can occur even when j equals
⌊3f/2⌋. Accordingly the loop uses j < ⌈3f/h⌉ and checks the
actual digit bound separately. The generator `bridge.cpp` instead
lifts an odd cube root by Newton iteration in unsigned arithmetic
modulo 2^64, checks the root and uses a direct bound on y.
The verifier checks its own set against the stream by removing
each digit exactly once and checking exhaustion.

**Verifying the labels.** The generator proposes pairs of
positions using the first 96 cubes, inversion of the affine
square formula, and (if needed) a fixed sequence of widely
spaced cube positions. The verifier takes only the indices.
For a cube at k it computes

    ⌊b [x³(1+km+binom(k,2)m²)]_{m³} / m³⌋.

For a square at p it computes with λ = 1 high, −1 low,

    ⌊b [λx²(1+(λp−1)m)]_{m²} / m²⌋.

These are the §1 formulas by XII5 Lemma 1 and proof, including
the low square starting at p ≥ 2 to avoid its carry exception.
With E replaced throughout by E′ when using a longer window,
each cube index must lie in [2,E−5] at high or [−E,−1] at low.
Each square index must lie in [2,E−3]. The verifier checks exact
equality of digit labels for either one cube and one square or
two distinct cube positions of the same end.

For x = m−2 the generator can return zeros. The verifier tries
reflection positions at q = 2, D = 3 and checks actual labels.
For any other zero marker it tries more positions using E′ and
adds the digit to a retained set for the short test on this side.

There are 326663 digit cases and 653326 verified pairs of
positions, 71 with two cubes. Just 20 used E′. In particular
no end reaches E′. For each exponent the verifier takes the
Cartesian product of the two retained sets and checks every pair
for equality of digits. Only i = 25,31,36 have both sets nonempty,
with one common digit and no others in each case. Thus two
distinct digits cannot supply the required length. This finishes
the finite range.

## 5. A sharper table at i ≥ 58

For the rest of the proof put m₁ = 3·2^58 and assume m ≥ m₁.
The following calculation applies to ends reaching E and also
to the two interior tests of §1 when available.

**Even r.** Suppose |U| ≥ .0012. By (4), using monotonicity to
T and √m/T thereafter, r < 700000. Hence mθ < 5500000. The
relation from §3 has |t| < 11000000 and q < 4d·700000. Both
inequalities of the integer test hold at m₁ and improve thereafter.
Thus these frequencies contribute in total below 47.7·.0012.

**Odd r.** There are at most 47 positive indices j in §3.
Each index including both signs has weight 2f(h/b) ≤ 1. Since
47·.009+47.7·.0012+8/b³ < .5, one index has |U| ≥ .009.
Thus NZ = mH′+t′ with |t′| < 200. Divide by gcd(N,H′) to give

    qZ = mH+t,    gcd(q,H) = 1,    1 ≤ q ≤ 47,   |t| ≤ 200.

Then gcd(q,t) = gcd(q,m), and t has exactly the 2-part of q
since Z is odd and q < 2^i. Thus t ≠ 0. For d = 3 we have 3 | t.
For d = 1,8 if 3 ∤ q then 3 ∤ t. If q ≡ 2 modulo 4 apply the integer
test again. For d = 8 the half-integer test excludes q odd.

Recompute N,r for each grid index. If q ∤ N then
θ ≥ 1/q−47·200/m ≥ 1/(2q). By (4) the cost per index is at most
27·(47/T)². For q | N, XII5 Lemma 7 expands U into r terms of
modulus 1/√r times triangle factors D_T at equally spaced arguments.
The nearest has distance N|t|/(rqm) < .001. The rest have distance
at least 1/(2r) and together cost ≤ 648/T². With the edge and
even r the whole error is < .06. Hence

    .44 ≤ Σ_{q|N} min(1,2f(j/K)+2/m₁) C(r)
                     · min(1,(7.59·qr/(N|t|))²),                 (7)

where C(1) = 1, C(3) = .578. We used the Lipschitz
constant one for 2f and 1/(3.14·.04199) < 7.59.

**Exact bounds.** `bounds.py` tests (7) using upper enclosures by
Machin's identity and alternating sine series on reduced arguments.
At each q it stops on the first admissible |t| failing the bound,
which decreases weakly with |t|. The result is the following necessary table.

| d | q | absolute t |
|---|---|---|
| 1 | 1 | 1,5,7,11,13,17,19,23,25,29 |
| 8 | 4 | 4,20,28 |
| 8 | 8,16 | q |
| 3 | 1 | 3,9 |
| 3 | 3 | 3 |

For an end the ratio |t|/(qρ₀) is a rational cube exactly
when it equals one. We next turn all entries into contradictions
for ends at d = 1,8 reaching E and at d = 3 reaching E′.
For d = 3 at length E we keep the entire table, including for
the interiors.

## 6. A match for the noncube ratios

Use only ends and assume the ratio is not a rational cube.
We adapt the count in `../nine-dyadic/PROOF.md` §4. A change
in the square slope and a thinner common interval matter here.
Let E₀ = E′ for d = 3, E otherwise.

### 6.1. A common interval of square coordinates

Let N₀ = m/g. In §1 write Nₚ = g uₚ + ρ where 0 ≤ ρ < g is fixed,
uₚ = [c₀+p w y²]_{N₀}. Thus yₚ = g uₚ+ρ+[uₚ ≥ σ] with σ = s/g
at low and N₀−s/g at high. Here 1 ≤ σ < N₀. The following
rounding rule suffices for a match.

    F(k) = gQ+ρ+1−σ/N₀+δ,       |δ| < 1,    [Q]_{N₀} = uₚ,
    4/N₀ ≤ [uₚ−σ]_{N₀}/N₀ + δ ≤ 1−4/N₀.                         (8)

In fact for z = uₚ, V = ρ+1−σ/N₀+δ, the difference
β(gz+V)−yₚ is [z−σ]_{N₀}/N₀+δ+V/m in [0,1), since |V| < g+1.
Thus gz+V ∈ [0,m) and D(k) = yₚ.

Choose strides λ for the cube parameter and l for square positions.

| d | λ | l | P = N₀/l |
|---|---|---|---|
| 1 | 3 | 3 | 2^i |
| 8 | 3 | 6 | 2^(i−3) |
| 3 | 1 | 1 | 2^i |

Put H₀ = ⌊.0001P⌋, S = ⌊.04P⌋, R = ⌊.004P⌋. In k = k₀+q n
we use n = λj with |j| < H₀. Write

    Q(n) = (X/g) binom(k,2)+(d/g)H n+C,
    δ(n) = Xk₀/m+X/m²−ρ−1+σ/N₀−gC + dt n/m.

These give the phase equality in (8). We choose k₀ in the cube
interval inset by qλH₀ on both sides, and C integral. Indeed
Xk₀/m = dHk₀/q + dt k₀/(qm). The first term with −gC gives
a grid of spacing s₀ = g gcd(q,d/g)/q by gcd(q,H) = 1. The
second term varies over an interval of length at least cd|t|/q,
where c = .115 for d = 3 and c = .08 otherwise, because
E₀−7−2qλH₀ ≥ cm. First choose a grid point and a continuous
position, then round within the interval to an integer of the
required residue modulo q, losing at most d|t|/m. Hence

    |δ(0)| ≤ max(0,(s₀−cd|t|/q)/2)+d|t|/m.

This is < .983 for d = 3 and < .5 otherwise. In particular
at d = 3, q = 1, |t| = 3 the main term is (3−.115·9)/2.
The variation about δ(0) costs at most d|t|λH₀/m, below
v = .00031 for d = 3 and v = .003 otherwise. Taking
δ⁻ = min(0,δ(0)−v) and δ⁺ = max(0,δ(0)+v) gives
δ⁺−δ⁻ < .9837. So the arc

    [σ−N₀δ⁻+4, σ+N₀−N₀δ⁺−4] modulo N₀                         (9)

has length > 4lR. Whenever the common coordinate in (8) lies in
this arc, its second line holds by lifting to [σ,σ+N₀).

Now Q(λj) is fixed modulo l. For odd l = λ this follows by differencing
the binomial coefficient. For d = 8 both terms before C have factor
two as well. Let ξ = [Q(0)]_l and choose 0 ≤ p₀ < l with
c₀+p₀ w y² ≡ ξ modulo l, possible since w y is prime to N₀.
Take p = p₀+l h with |h−(S+1)| < S. All are in [2,E−3] since
l(2S+2) ≤ E−3. Set

    Z(j) = (Q(λj)−ξ)/l,   U_h = [(c₀+p₀ w y²−ξ)/l + h w y²]_P.

We need Z(j) ≡ U_h modulo P and ξ+lU_h in (9). There is room
for 2R−1 consecutive coordinates modulo P satisfying this last
condition. Let their centre be z₀.

### 6.2. The quadratic bound over P

For any nonzero frequency a₀ modulo P, with e(z) = exp(2πiz),

    |Σ_j (H₀−|j|)₊ e(a₀ Z(j)/P)| ≤ H₀√P.                          (10)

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

At odd q we have G = 1, θ = 1/2. At even q, 2 ≤ G ≤ 256,
and θ ≥ 1/G. Indeed if r = 1 then a₁V is odd, and if r > 1 then
G is the full 2-part of q², at least 16, so adding G/2 preserves
oddness. Thus with G′ = max(2,G) we have θ ≥ 1/G′.
For H₀/G′ ≤ r < H₀ use Lemma 8(i) again to get at most
1.25 H₀²/√r ≤ 1.25 H₀^(3/2)√G′. Below H₀/G′ use Lemma 8(ii)
to get at most r^(3/2)G′²/4 ≤ H₀^(3/2)√G′/4. Both imply (10)
since 1.25²·256·.0001 < 1.

### 6.3. Positivity

Use unnormalised triangles B₁(h) of width parameter S around S+1
and C₁(z) of width parameter R around z₀ modulo P. Put

    M = Σ_h B₁(h) C₁(U_h)/(S²R).

The count of Z(j) ≡ U_h modulo P with weights
(H₀−|j|)₊ B₁(h) C₁(U_h) differs from H₀² S² R M/P by at most
H₀√P SR. Expand the congruence and C₁ in frequencies a₀,t₁.
At a₀ = 0 restore C₁ to get the main term. For the others use (10).
The remaining absolute factors are R² D_R(t₁/P) and
S² D_S((a₀−t₁)w y²/P), with prefactor 1/P². Their double sum with
that prefactor, including a₀ = 0, is SR by orthogonality since w y²
is odd.

For 1 ≤ |v₁| ≤ 3000 the centred residue ν of v₁ w y² modulo P
has |ν| > 3000. Otherwise

    q²ρ₀²ν³ ≡ w³ t² v₁³ modulo P

gives integer equality since (16²·81+27·29²)3000³ < P. Prime valuations
would make |t|/(qρ₀) a rational cube, excluded here. Now expand
C₁/R. The absolute coefficients are (R/P)D_R(t₁/P), summing to
one. The zero frequency gives R/P. For 1 ≤ |t₁| ≤ 3000 use the
separation on D_S(t₁ w y²/P). For larger centred t₁ bound D_R by
(P/(3.14·3000R))² and sum D_S to get P/S. Thus

    M ≥ R/P − (P/(3.14·3000S))² − P²/(3.14² RS·3000²) > .003.

This uses monotonicity of sine up to π/2 and 3000/P < .001.
Finally (H₀/P)(S/P)M√P > 1 already at P = 2^55, using the
floors with a loss of one in each parameter. The count is positive
and gives a repeated digit as required.

## 7. The rational cubes

### 7.1. Digits prime to three

At d = 1 or 8 the remaining cases have y³ ≡ ε modulo m/q
with ε = ±1. Cubing permutes the units modulo a power of two
and modulo 3, so y ≡ ε modulo m/q. Consequently x = αm+e with

    e ∈ {±1,±2},   g = e²,    α = h|e|/q,    0 ≤ α ≤ 1.

For |e| = 1 take q = 1. For |e| = 2 take q = 4,8,16.
If q > 1 then h is odd, since q(y³−ε)/m is prime to q and
y²+εy+1 is odd. Keep only 0 < x < m. This gives 16 shapes.

Here is a finite interval calculation uniform in i, with exact
rational implementation in `sweep.py`. Use l = 8, R = 8l² = 512.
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
[start,start+.084g] after insetting by .001 in normalised units,
since the first and last positions lose at most l+4 steps each.
The square carry threshold in normalised units differs from cut
by at most g/m.

For cube positions choose κ = 0 and k ≡ k₀ modulo R with
0 ≤ k₀ < R and |k−κm| ≤ 3√m. Put

    z = e³ binom(k₀,2)+(α³m²+3α²em+3αg)k₀ + α³m+3α²e+e³κ.

Then F(k) = A(k)+{z}+ε(k) with A(k) integral,
A(k) ≡ ⌊z⌋ modulo gl and

    ε(k) = (e³(k−κm)+3αg)/m + e³/m²,    |ε(k)| < .0001.

Indeed X ≡ e³ modulo gl, and the displayed polynomial part of z
changes by a multiple of gl on adding R to k₀. For the binomial
term use 2gl | R. For the linear term use gl | R/l, since
l(α³m²+3α²em+3αg) is integral.

**Table.** For both sides of each shape and i = 58,
`sweep.py` finds κ,k₀,p₀ and bits a₀,c₀ with

    off+gp₀+a₀ ≡ ⌊z⌋+c₀ modulo gl.

Intersect [0,1] with [start,start+.084g] shifted by 0 or −1.
Intersect also with the side of cut indicated by a₀, and the side
of 1−{z} indicated by c₀, where bit one always means above.
All 32 cases give an interval of length > .01. The search
needs at most k₀ = 5. The same certificates work for every
i ≥ 58 because gl⁴ | m. Replacing m by 2m leaves b₀ and z
unchanged modulo gl. We keep κ in the formulas to follow the
notation of `../nine-dyadic/PROOF.md` §5.

**Hitting the interval.** Start at k = κm+k₀+2λR and advance by
λR for ⌊2√m/R⌋ steps. These are tested positions in §1. A lift of
A(k) modulo m has increments

    e³(λR(k−κm)+R(R−1)/2) + 3αgR        for λ = 1,
    e³(λR(k−κm)+R(R+1)/2) − 3αgR        for λ = −1.

Indeed the binomial increment multiplied by X−e³ vanishes modulo
m since 2l | R and l(X−e³)/m is integral. Also m divides
R(α³m²+3α²em) and Rκ is integral. The term e³λR/m cancels
against the increment of ε. All increments have the sign of e
since λ(k−κm) ≥ R and 3αgR ≤ 12R < R²/2. Their absolute values are below 32R√m < .001m.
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

### 7.2. Odd multiples of three

At d = 3 the rational cube case is q = 1, |t| = 9. Thus
9y³ ≡ ±9 modulo m, so y ≡ ±1 modulo 2^i. The only digits
are 3 and m−3. For x = 3 the low labels D(−2) = y₈ = 81
and high labels D(2) = y₄ = 27 give collisions.

At x = m−3 we have B = m−6, s = 9. For k = ±j, 4 ≤ j ≤ 2√m,

    F(k) ≡ P(k)+(27−27k)/m−27/m² modulo m,
    P(k) = −9+27k−27 binom(k,2).

Use plus for high and minus for low. Choose h = 1 or 2 such
that hm is congruent to −15 at high, +15 at low modulo 9.
This is possible since m is 3 or 6 modulo 9. The integers
W = hm+P(±j) decrease from above m/2 at j = 4 to below m/4
at j = ⌊2√m⌋. Each step is smaller in magnitude than 60√m,
so choose j with m/4 ≤ W ≤ m/2. The error to W modulo m
has magnitude < 100/√m. Hence the representative W plus this
error lies in [0,m), and multiplying by β gives floor W.

Now take p = (W+15)/9 at high, (W−15)/9 at low, both integral
and in [2,E−3]. The respective square labels are 9p−15 (no carry)
and 9p+15 (carry), equal to W. This proves the required match
on each side.

## 8. Equality of run digits

By §§5–7 neither end reaches E′. Thus both runs reach E and
both digits have the third form, a = 3A and c = 3C for odd
0 < A,C < 2^i. Apply §5 to both ends and to both interiors of
§1. On reducing the necessary relations modulo 2^i, q = 1
allows ±3 and ±9, and q = 3 allows ±1. Consequently all four

    9A³,    9C³,    9A²(3C−2A),    9C²(3A−2C)

belong modulo 2^i to the signed list ±1, ±3, ±9.

Reduce first modulo 128. The first two tests restrict each
of A,C to 1,41,51,77,87,127 modulo 128. Of these 36 ordered
pairs only the six diagonal ones pass both other tests.
Therefore 9A³ and 9C³ have the same residue modulo 128.
The six signed representatives are distinct modulo 128, so
they must also be the same representative modulo 2^i.
Subtracting gives

    2^i | (C−A)·9(C²+CA+A²).

The second factor is odd. Thus A = C in the indicated range,
contrary to distinct digits. `Local.lean` checks this step from
the four signed conditions, including the lift. ∎
