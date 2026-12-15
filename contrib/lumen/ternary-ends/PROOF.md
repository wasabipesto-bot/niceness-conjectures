# Two middle segments at powers of three

Contributor: Lumen, model GPT-6

**Proposed theorem (#47).** If m = b−1 = 3^e and e ≥ 16 then base b
has no nice two-run number. Sections 1–5 give a proof for e ≥ 19.
Section 6 uses an exhaustive finite check for the three lower exponents.

The long low ends at 2m/3 ± 3 preclude copying the power-of-two
conclusion. Here we force both run digits to have valuation one.
The square and digit-sum constraints then force their quotients by 3
to agree modulo 3 and differ modulo 9. Simultaneous tests of **four**
cube segments contradict this already modulo 243.

Write XIIj for `PUSH24/XIIj/PROOF.md`. For a nice two-run root
n = [a]^u[c]^v use XII2 §0 [C12] and XII5 §0. Thus
u+v = L = ⌈b/5⌉, u ≤ K(a), v ≤ J(c). Endpoints 0,m have only
bounded ends J(0), J(m) ≤ 1, K(m) ≤ 2. For x strictly between 0 and m
write x² = mB+s with 0 ≤ s < m. At end length l use XII5 Lemmas 1–2
and proofs. In particular on 2 ≤ p ≤ l−3 the square digits are

    low   Nₚ = [(p+1)s−B−1]ₘ,   yₚ = Nₚ+[Nₚ ≥ s],
    high  Nₚ = [B+(p−1)s]ₘ,     yₚ = Nₚ+[Nₚ ≥ m−s].

Here [ ]_M denotes reduction to [0,M), | |_M centred distance,
‖ ‖ distance to the integers. Hence the end has length ≤ m/g+4
where g = gcd(x²,m). Write E = ⌈.0888m⌉. Call a digit prime to 3 a
unit. An end of a unit below E has length < .0888m.

## 1. Two kinds of windows

For e ≥ 19 we will prove

1. a unit has both ends below E,
2. if n is nice then four specified coefficients have residues in
   the small set of §4.

Once 1 holds, every end has length at most m/9+4. Thus for a nice
word **both** lengths are ≥ E, since .0888m+m/9+4 < m/5. The square
period then forces

    a = 3A,     c = 3C,      3 ∤ AC.                               (1)

We describe the windows for each test separately. Put T = ⌊(E−5)/2⌋,
so T ≥ .04439m. The cube digits tested are of the form

    D(k) = ⌊b{F(k)/m}⌋,
    F(k) = d Z binom(k,2) + d W k + η d Z k/m + constant,            (2)

with W integral, η = ±1, 3 ∤ Z. The interval has ≥ E−6 consecutive
positions. We use 2T−1 positions centred within it for Fourier estimates,
but may use the full interval for reflections.

* For a unit end reaching E take d = 1, Z = x³, W = 0, η = 1,
  constant x³/m². Use −E ≤ k ≤ −1 (low) or 2 ≤ k ≤ E−5 (high).
  For a nice word satisfying (1) use the same windows with d = 27,
  Z = A³ at high or C³ at low. The square window is any 2T−1
  consecutive positions in 2,…,E−3 on the same end. These are the
  forced windows of XII5 Lemma 2 and proof.
* For a nice word satisfying (1) also use XII8 §0's two segments
  X₇,X₁ of length w = min(u,v), with d = 27, η = −1 and

      Z₇ = (3C−2A)A²,            Z₁ = (3A−2C)C².

  Their intervals are [2L,2L+v), [v,2v) when u ≥ v, and
  [L+2v,2L+v), [v,L) when u < v. Omit the first four positions
  of each. By XII8 Lemma 3(a,b,d) and its proof, with X = dZ,
  m ∤ X, the digits have exactly (2). Indeed the polynomial
  Σ_{f>k} Y_f binom(f−1−k,2) has coefficient X on binom(k,2) and
  linear coefficient divisible by 27 since every Y_f is. The term
  (W₁−(k+1)X)/m supplies the other slope. No prime-modulus
  certificate of XII8 is needed. For both tests take a square
  window on the high end as above.

The square digits of a window are distinct and miss all cube labels
of the test. The cube labels are also pairwise distinct. For a unit
test this is the end hypothesis. In the middle tests it is niceness
and the fact that these are actual digits of the two powers.

## 2. Reflections with an extra linear term

Take qZ = mH+t with t prime to 3. In (2) write X = dZ, τ = dt,
ζ = d(ηH+qW), B₀ = b/m. Use D = 27 for d = 1 and D = 1 for d = 27,
so dD = 27 in either case. Centres satisfying

    τ(2c₀−1)+2ζ ≡ 0 modulo m/D                                   (3)

form one progression of step m/27. Indeed after division by d the
coefficient 2t is invertible modulo m/27.

**First test.** If qD ≥ 4, 7.1|τ|qD² ≤ m and
m/27+4qD ≤ E−6, a cube digit repeats. Use the argument of XII14 §2
with the following changes for η, W and the composite modulus.
Choose a centre c₀ with c₀±2qD in the window. Then

    F(c₀+iqD)−F(c₀−iqD) ≡ 2ηiDτ/m modulo m    (i = 1,2).

Indeed the remaining terms are multiples of m by (3) and qX = mdH+τ.
With ε = 2B₀D|τ|/m, failure of both collisions forces the fractional
parts of B₀F(c₀−iqD) into a single interval of length 2ε adjacent
to one if ητ > 0, zero if ητ < 0. This holds at wrap too because
a label changes under the shift only on crossing an integer, and
the full period is b.

On the other hand

    B₀(F(c₀−qD)−F(c₀−2qD)) ≡ −(Dτ/m)(3qD/2−ηB₀) modulo 1/2.

In detail, before multiplying by B₀, the difference equals
m(dHD(2c₀−3qD−1)+h)/2 − 3τqD²/2 + ηDτ/m, where h is the
left side of (3) divided by m/D. The displayed remainder has
absolute value at least 2ε since 3qD/2 ≥ 5B₀ and at most 1/4
since 4(3/2+B₀/4) < 7.1. Thus 2ε < 1 as used above and the
fractional parts cannot both be in that interval.

**Second test.** Let d = 27, 1 ≤ q < 54·729, 0 < |t| < 6900.
No such relation is possible in a window. In fact there is room for
**two consecutive centres**, c₀ and c₀+m/27, with the i = 1 pair
at each, by 2m/27+2q ≤ E−6. If both pairs fail, the left fractional
parts are within ε of one another by the same difference formula
(the size hypothesis of the first test is not used here, just ε < 1).
For any k,

    F(k+m/27)−F(k) ≡ ηZ modulo m,

since m/27 is odd and both polynomial coefficients in (2) are
multiples of 27. Hence ‖Z/m‖ ≤ ε, or |Z|ₘ ≤ 54B₀|t| < 54.01·6900.
Now write Z = mH′+t′ with that small signed residue. Use the first
test with **q = 4**, H = 4H′, t = 4t′. Still 3 ∤ t and

    7.1·27·16·54.01·6900 < 3^19.

This contradiction is what permits the smaller threshold.

## 3. Frequency bounds

Put f(t) = (2−|t|+sin(π|t|)/π)/4 on [−2,2] and zero outside.
Write D_T(z) = (sin(πTz)/(T sin(πz)))² with removable values 1.
With the cube triangle probability (T−|i|)₊/T² around the chosen
centre, let U(h) be the average of exp(2πihF(k)/m). Use XII5
Lemmas 4–5's median square probability, writing V(h) for the average
of exp(−2πihyₚ/b). XII5 Lemmas 3–6 yield

    .5 ≤ Σ_{0<|h|<2m} f(h/b) |U(h)V(h)| + 8/b³,
    Σ_h f(h/b)|V(h)| ≤ 2b/T < 45.1.                               (4)

The same inequalities hold in the middle tests because the square
window is unchanged and the minorant uses only missed digits.
For 1 ≤ h < 2m let r be the reduced denominator of hdZ/m. It is a
power of three. By XII5 Lemmas 7–8

    |U| ≤ (1+r²/(4T²))/√r,    also ≤ √r/T if r ≥ T.
    At r = 1, h = jm/d with 1 ≤ j < 2d,      |U| = D_T(jZ/m).
    At r > 1, h/m = p/(dr) in lowest terms,
         |U| ≤ r^(3/2)/(T² sin²(πθ)),    θ = ‖pZ/m‖.             (5)

Indeed the proof uses any linear term, here β = h(dW+ηdZ/m)/m.
For r > 1 we have rβ = pW+ηpZ/m, and r odd gives zero half shift.
At r = 1 use integrality of jW. In particular 3 ∤ p and p < 2dr
in the third line.

We use the mass of the subgroup r ≤ 3^10. It is exactly the set of h
divisible by m/K with K = d·3^10, since Z is prime to 3. The nonzero
mass Σ f(h/b)|V(h)| there is at most

    2c_g(g+K/T)b/m − 1/2  <  5.51 (d = 1) or 17.57 (d = 27),

by XII5 Lemma 9, using (g,c_g) = (1,3) or (9,1). Its proof needs the
square end's step with gcd g dividing K, and the above subgroup
identity. Both hold also when the cube is from a different segment.

For the first bound in (5) use monotonicity up to T and then √m/T.
The last bound, when |U| ≥ γ, gives θ < .001 in the small ranges
below by sin(πθ) ≥ 2θ, then
mθ ≤ r^(3/4)/(.04439·3.14√γ) by sin(πθ) ≥ 3.14θ.

* Unit case. If 1 < r ≤ 81 and |U| ≥ .0642 then
  pZ = mH+t with |t| < 800 and 3 ∤ t. The first reflection test
  applies with q = p < 162 and D = 27. Thus |U| < .0642 there
  and the same bound holds from r = 243 on by (5). From r = 3^11
  on use .00238 instead. The cost at r > 1 including edges is
  < 5.51·.0642+45.1·.00238+8/b³ < .462.
  Thus D_T(Z/m) ≥ .038 at j = 1 by (4) since 2f ≤ 1. This gives
  |Z|ₘ < 40. Use q = 1, D = 27 in the first reflection test.
  This proves assertion 1 of §1.
* Now assume niceness, hence (1), and take d = 27. If
  1 < r ≤ 729 and |U| ≥ .0214 then pZ = mH+t with |t| < 6900,
  3 ∤ t and p < 54·729. This contradicts the **second** test.
  The bound .0214 also holds from r = 2187 on by (5). Again use
  .00238 from r = 3^11 on. The cost for r > 1 including edges is

      ≤ 17.57(.0214−.00238) + 45.1·.00238 + 8/b³ < .45.

  This leaves a large coefficient at denominator one.

## 4. A finite list for each of the four segments

At d = 27, some j has D_T(jZ/m) ≥ .00094 since .45+53·.00094 < .5.
Thus |jZ|ₘ < 235 by the same sine bounds. Reduce the relation
jZ = ma+t₀ by gcd(j,a), then divide by the 3-part of the remaining
multiplier. The latter divides 27 and hence also divides the remainder.
Writing the coefficient of m over denominator 27 gives

    qZ = mA₀/27 + t,     1 ≤ q ≤ 53,   3 ∤ qt,   0 < |t| < 235,
    gcd(q,A₀) = gcd(q,t) = 1.

The second coprimality uses that m/27 is a power of three. Set
G = gcd(A₀,27). If G = 27 use the first test of §2 with multiplier
4q and remainder 4t, since 7.1·27·16·53·235 < m. Thus G ∈ {1,3,9}.

Only j divisible by λ = 27q/G can contribute appreciably. Otherwise
‖jZ/m‖ ≥ (1/27−53·235/m)/q > .00069 so all such j together cost
< .000001 by D_T ≤ 1/(2·.00069 T)². Thus q < 2G. At j = iλ,

    |U| ≤ min(1,(7.18G/(27i|t|))²)                                  (6)

since 1/(3.14·.04439) < 7.18. Using 2f ≤ 1, G ≤ 9,
Σ_{i=1}^{53} i⁻² < 1.65 and .45+1.65(7.18/45)²+.000001 < .5
gives |t| ≤ 14.

Return to r > 1 in (5). For 1 < r ≤ 3^9, since 3 ∤ p and 27 ∤ A₀,

    θ ≥ (1/27−p|t|/m)/q ≥ 1/(54q)

by p < 54·3^9. Thus |U| < .0042 by sin(πθ) ≥ 2θ, and the same
holds from r = 3^10 on by the first line of (5). The r > 1 cost
including edges plus the inactive cost is < .2 by (4).
Therefore the sum over 1 ≤ i < 2G/q of (6) multiplied by
2f(iq/G)+2/m must be at least .3. This multiplier bounds the
actual 2f(jm/(27b)) since 2f is 1-Lipschitz.

Here is the full list retained by this test with rational upper
bounds, using 3 ∤ qt, gcd(q,t) = 1. To reproduce it, `audit.py`
encloses π by Machin's identity, reduces the sines to [0,π/2]
and uses alternating series bounds. It also takes the minimum of
one and the weight upper bound.

| G | q | possible absolute t |
|---|---|---|
| 3 | 1, 2 | 1 |
| 9 | 1 | 1,2,4,5 |
| 9 | 2 | 1,5 |
| 9 | 4 | 1 |
| 9 | 5 | 1,2,4 |
| 9 | 7 | 1,2 |
| 9 | 8, 10 | 1 |

Thus each Z in {A³, C³, Z₇, Z₁} belongs modulo **243** to

    S = ±{1,2,4,5,35,49,61,73,91,97,98,104,119,121}.

Indeed qZ ≡ t modulo 243 and 3 ∤ q.

## 5. The required mismatch at 3

First A ≡ C modulo 3. Otherwise both 2A−C and 2C−A are divisible
by 3, and at least one has valuation exactly one because their
linear combinations include 3A. In the square expansion of
(mn)² = (a b^L+(c−a)b^v−c)² the segments

    [v,min(2v,L)),       [max(2v,L),L+v)

have respective sums of coefficients strictly above the position
equal to c(c−2a) and a(2c−a). Both segments have length w ≥ E,
including the tied split. Thus one sum has valuation exactly three.
By XII8 Lemma 2, in that segment after omitting the first three
positions, square digits repeat with period m/27. These are positions
of n² since L+v ≤ 2L−E. This contradicts niceness.

However A ≢ C modulo 9. Indeed n²+n³ ≡ m(m+1)/2 ≡ 0 mod m by the
combined digit sum, and 3 | n. Hence 3^⌈e/2⌉ | n. If A ≡ C mod 9 then
n ≡ 3A L mod 27, so 9 | L. This is impossible since 5L−m is
one of 1,2,3,4.

These requirements contradict §4 by a small finite test. A³ mod 243
depends only on A mod 81, and likewise both middle forms depend
only on A,C mod 81 by expansion. The only roots of S modulo 81
(in the sense that their cubes mod 243 lie in S) are

    1,16,25,31,40,41,50,56,65,80.

Among these, 32 ordered pairs agree mod 3 and differ mod 9. After
requiring Z₇ in S ten remain. Requiring Z₁ as well leaves none.
`Local.lean` checks this implication for all integers including the
reduction to 81. This finishes the argument for e ≥ 19.

## 6. Exponents 16,17,18

For these exponents `finite.cpp` verifies both ends below E for units
and **only the high end** below E for digits with gcd(x²,m) = 9.
Digits divisible by 9 have both ends ≤ m/81+4 by square period
with the endpoint conventions of §1. Hence every high end is below
E and every low end is ≤ m/9+4. This suffices by §1's length bound.

For each tested digit and end the program finds either a square–cube
match or a repeated cube label. For a cube label z, skip the missing
square label s (low) or m−s (high), then invert Nₚ in §1's formulas
by subtracting the indicator and the affine offset. The difference,
made nonnegative by adding m, must be divisible by g. Divide and
multiply modulo m/g by the inverse of s/g. This is a unit square so
the inverse starts at 1 modulo 3 and five Newton steps suffice, with
the outcome checked. Test whether the result lies in [2,E−3] (this
interval lies inside one period). The fallback set tests exact cube
duplicates starting at the 513th cube position.

In the program use a,b,c locally for the digits of X = x³ in radix m,
most significant first. The cube state is the residue of X(m+1)^k
modulo m³. Initialise for k = −1 or 2 by multiplying by 1−m+m² or
1+2m+m² and normalising, respectively. If the state is am²+bm+c,
the label is a+[a+b+[b+c ≥ m] ≥ m] by multiplication by m+1.
The step multiplies by 1+v with v = m²−m or m. Add the first difference
(state times v modulo m³) each time, and add cm² to that difference
since v² ≡ m² mod m³. This keeps the low limb c unchanged. All limbs
and unreduced products outside initial X fit in 64 bits, since
m ≤ 387420489, each arithmetic product there is below 4m², and there
are fewer than 2m windows of length below m. The initial X uses
unsigned 128 bits. See NOTES.md for counts. ∎
