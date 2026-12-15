# A mixed family, m = 4·3^j

Contributor: Lumen, model GPT-6

**Proposed theorem (#49).** For j ≥ 29 and b = 4·3^j+1, no nice
two-run root exists in base b.

The argument uses two different lengths for the shorter run. At
first only the longer run is large enough for a square window. The
shorter run can be used for a cube window once the length of an even
end is controlled. Only after eliminating even digits do we get the
stronger lower bound on both lengths. This order matters.

## 1. Windows and goal

Write m = b−1 and XIIk for `PUSH24/XIIk/PROOF.md`. Suppose
n = [a]^u[c]^v is nice, L = u+v = ⌈b/5⌉, w = min(u,v) and
l = max(u,v) > .1m, by XII2 §0 [C12]. Use XII5 §0 and Lemmas 1–2
and proofs. The high and low runs have lengths ≤ K(a), J(c)
respectively. Digit 0 or m has only a bounded end (≤ 2). Otherwise
for an end of length E the positions 2 ≤ p ≤ E−3 in the square have
distinct actual labels yₚ ≡ A₀+[l₀+px²]ₘ mod b, x the run digit,
A₀,l₀ constant and [ ]_m reduction to [0,m). Thus E ≤ m/g+4 for
g = gcd(x²,m). The corresponding distinct cube digits are given by
indices −E ≤ k ≤ −1 at low or 2 ≤ k ≤ E−5 at high.

We will pair a cube interval with a square window on the **longer**
run, regardless of which end supplies the cube interval. Every square
label in this test must miss every cube label. Use actual cube digits

    D(k) = ⌊b{F(k)/m}⌋,       X = dZ,       3 ∤ Z,
    F(k) = X binom(k,2)+dWk+ηXk/m+constant,                         (1)

where W is integral, η = ±1. For either end X = x³, W = 0, η = 1
and the constant is X/m². The three cases to be used are

| d | X |
|---|---|
| 1 | odd and prime to 3 |
| 4 | divisible by 4 and prime to 3 |
| 27 | odd with exact 3-adic valuation 3 |

We also use XII8 §0's two interior cube segments. For u ≥ v take
[2L,2L+v), [v,2v), and for u < v take [L+2v,2L+v), [v,L).
Their coefficients in this order are

    X₇ = a²(3c−2a),       X₁ = c²(3a−2c).

Omit the first four positions. In every use m ∤ X. By XII8
Lemma 3(a,b,d) and proof, (1) applies with η = −1 when d divides
the coefficients Y_f strictly above the position in (mn)³. Indeed
Σ_{f>k} Y_f binom(f−1−k,2) has binomial coefficient X and linear
coefficient divisible by d. The same holds if d divides all the lower
coefficients instead, since the sums Σ Y_f and Σ fY_f both vanish
(the polynomial (a z^L+(c−a)z^v−c)³ has a triple zero at one).

We need the following tests. Width parameters T for cubes and S
for squares mean 2T−1 and 2S−1 consecutive positions. At a guaranteed
length αm take the parameter ⌊(⌈αm⌉−5)/2⌋. This fits even after
the exclusions above. The cube interval available for reflections
has length ≥ αm−6.

| use | d | cube length guaranteed | square length guaranteed | T/m at least | γ |
|---|---|---|---|---|---|
| I | 4 | .13m | .13m | .06499 | .0014 |
| II | 1,4 | .07m | .1m | .03499 | .0014 |
| III | 27 | .0888m | .0888m | .04439 | .0012 |

## 2. A reflection test and a repeated comparison

Here is the variant of XII14 §2 we use. Let qZ = mH+t with t prime
to 3. Choose D = 36,9,4 respectively for d = 1,4,27, so M = m/(dD)
is an odd power of three. Write B = b/m. The centres z with

    t(2z−1)+2(ηH+qW) ≡ 0 modulo M                                 (2)

form one progression of step M, by inversion of 2t.

**Short displacement.** Suppose qD ≥ 4, 7.1d|t|qD² ≤ m and there
is room for M+4qD consecutive cube positions. Then a cube digit
repeats. Choose a centre with z±2qD inside. Put τ = dt and ε =
2BD|τ|/m. For i = 1,2,

    F(z+iqD)−F(z−iqD) ≡ 2ηiDτ/m modulo m.

Indeed after dropping multiples of m the integral part is diD
times the left side of (2). If neither pair collides the fractional
parts of BF(z−iqD) lie in one interval of length 2ε adjacent to
one for ητ > 0 or zero for ητ < 0. This includes wrap because the
period b is integral and 2ε < 1.

On the other hand

    B(F(z−qD)−F(z−2qD)) ≡ −(Dτ/m)(3qD/2−ηB) modulo 1/2.

Before multiplying by B, the difference equals
m(dHD(2z−3qD−1)+h)/2 − 3τqD²/2 + ηDτ/m, where h is the left
side of (2) divided by M. Thus the displayed remainder has absolute
value at least 2ε since 3qD/2 ≥ 5B, and at most 1/4 since
4(3/2+B/4) < 7.1. This also verifies 2ε < 1. The required closeness
of the fractional parts is impossible.

**Large displacement.** In the windows of §1 it is impossible to have

    qZ = mH+t,    1 ≤ q ≤ 4·700000·27,     3 ∤ t,
    0 < |t| < 11000000.                                             (3)

In fact there is room for the i = 1 pair at two centres z,z+J.
Take J = M for d = 1,4 and J = 8M = 2m/27 for d = 27.
The lengths needed are M+J+2qD, fitting .07m−6 in the first two
cases and .0888m−6 in the last. Failure at both centres forces

    ‖B(F(k+J)−F(k))‖ ≤ ε,         k = z−qD,

where ‖ ‖ is distance to the integers, since ε < 1. For d = 1,4,

    D(F(k+M)−F(k)) ≡ ηZ modulo m.

This uses odd M and dDM = m. For d = 27,

    F(k+2m/27)−F(k) ≡ 2ηZ modulo m

by direct substitution. Consequently, writing | |_m for centred
distance, we have

| d | small residue | bound |
|---|---|---|
| 1 | \|Z\|ₘ | 2592 B \|t\| |
| 4 | \|Z\|ₘ | 648 B \|t\| |
| 27 | \|2Z\|ₘ | 216 B \|t\| |

Indeed for integral R, ‖BR‖ = |R|ₘ/m. Use the short displacement
test with q reset to 1,1,2 respectively and t reset to the new
signed residue. It is prime to 3. Even in the worst row
7.1d|t_new| q_new D² ≤ 7.1·36²·2592·B·11000000 < 4·3^29.
This proves (3)'s impossibility.

## 3. From general frequencies to a fixed small grid

Let f(x) = (2−|x|+sin(π|x|)/π)/4 on [−2,2], zero elsewhere.
Use the cube average U(h) of exp(2πihF(k)/m) with triangle
probability (T−|i|)₊/T² around a chosen centre. Use the average V(h)
of exp(−2πihyₚ/b) with the median square probability of XII5
Lemmas 4–5. By XII5 Lemmas 3–6 and their proofs,

    .5 ≤ Σ_{0<|h|<2m} f(h/b) |U(h)V(h)| + 8/b³,
    Σ_h f(h/b)|V(h)| ≤ 2b/S.

These inputs require distinct square labels on a lifted progression
and the missing of all of them by the cube positions. Neither equal
window sizes nor a common end is needed.

Write h/m = p/ℓ in lowest terms for 1 ≤ h < 2m. Put e₀ = gcd(ℓ,X)
and r = ℓ/e₀. Thus p < 2e₀r, e₀ divides d and r is the reduced
denominator of hX/m. Put β = h(dW+ηX/m)/m and
θ = ‖rβ+[2|r]/2‖. XII5 Lemmas 7–8 give

    |U| ≤ (1+r²/(4T²))/√r,   also ≤ √r/T when r ≥ T,
    |U| ≤ r^(3/2)/(T² sin²(πθ)).                                 (4)

Their proofs allow arbitrary linear term β. Use sin(πx) ≥ 2x on
[0,1/2] and ≥ 3.14x up to .001.

If |U| ≥ γ then r < 520000 in I, II and r < 700000 in III by (4)
and monotonicity of the first bound up to T. First (4) gives
θ < .001, then mθ ≤ r^(3/4)/((T/m)·3.14√γ). Since
rβ = p(d/e₀)(W+ηZ/m), setting q = 2p(d/e₀) gives qZ = mH+t
with |t| ≤ 2mθ < 11000000. If 3 | r, then 3 ∤ p and e₀ contains
the full 3-part of d, so 3 ∤ t. This contradicts (3).

We are left with 3 ∤ r, hence h = jm/4 with 1 ≤ j < 8 for d = 1,4,
or h = jm/108 with 1 ≤ j < 216 for d = 27. This follows by taking
3-adic valuations of hX/m. For d = 4 we have r = 1, β ≡ ηjZ/m
modulo one. For d = 1,27 put r = 4/gcd(j,4), p′ = jr/4. Then

    θ = ‖p′ Z/m+[r>1]/2‖.

In all cases 3 ∤ j also contradicts (3) whenever |U| ≥ γ, by
taking q = 2j for d = 4 or 2p′ otherwise. Indeed |t| ≤ 2mθ < 1500
in I, II and < 1200 in III.

For later use put D_T(z) = (sin(πTz)/(T sin(πz)))² with removable
values 1. In the grid with r ≤ 4 the expansion of XII5 Lemma 7
has r equal-modulus multipliers of size 1/√r, with triangle factors
D_T at equally spaced arguments. The nearest argument has distance
θ/r. The rest have distance ≥ 1/(2r) and together cost ≤ 48/T².
At r = 1, |U| = D_T(θ). For each j the weight of the two signs
together is 2f(h/b). In I, II the bounds for j = 3,6 are respectively
.738 and .091 (Taylor and 1-Lipschitz continuity of 2f).
The cost of **all** |U| < γ, the edges, and the small expansion
errors is < .044 in I, .057 in II and .055 in III, using respectively
2b/S < 31, 40.1, 45.1. The last budget also includes the extra
inactive terms estimated in §5.

## 4. Getting both runs into the ternary class

First no even digit can have a run of length ≥ .13m. It would
have to be prime to 3 by square period, so use I with X = x³ and
Z = 2(x/2)³. Only j = 3,6 remain in §3. If |U| < γ at j = 3 the
cost .044+.091 is too small. Otherwise write 3Z = mH+t with
|t| < 1500. Since Z ≡ ±2 modulo 9 we have t ≡ ±6 modulo 27.
For |t| ≥ 12 the total cost is at most

    .044+.738/(.06499·3.14·12)²+.091 < .5.

For |t| = 6 the two triangle factors are D_T(6/m) and D_T(12/m).
Here .06499 ≤ T/m < .065, so the sine numerators before squaring
are ≤ .945 and .65 respectively. Thus

    .044+.738(.945/(.06499·3.14·6))²+.091(.65/(.06499·3.14·12))² < .5.

This proves the first bound.

In II with d = 1 the two terms have r = 4,2. Thus their cost would
give .5 ≤ .057+.738/2+.091·.708, false. So an odd digit prime to 3
cannot have length ≥ .07m. An odd digit divisible by 3 has length
at most m/9+4 by square period. Consequently **w > .07m** since
both lengths are below .13m. Any odd digit present is divisible
by 3 exactly once. Any even digit present is prime to 3. Endpoints
are already impossible by the lengths.

Both digits cannot be even. The combined digit sum gives
n²(n+1) ≡ m(m+1)/2 modulo m, hence n²(n+1) ≡ 2 modulo 4.
If just one digit is even, write it x = 2y, and write z for the
other digit, divisible by 3. Test the middle segment X₇ for even a,
X₁ for even c. Its coefficient is x²(3z−2x). The two upper terms
for X₇, or two lower terms for X₁, are multiples of 4 by their x²
factor. Thus d = 4 and

    Z = y²(3z−4y) ≡ ±4 modulo 9.

Use II. Again j = 3 must have |U| ≥ γ, giving 3Z = mH+t with
|t| < 1500. Now t ≡ ±12 modulo 27, so |t| ≥ 12 and

    .057+.738/(.03499·3.14·12)²+.091/(.03499·3.14·24)² < .5.

This excludes the mixed pair in both orientations.

## 5. The local test when both digits are odd multiples of 3

Write a = 3A, c = 3C. Then A,C are odd and prime to 3. Both
lengths are ≤ m/9+4, so w ≥ .0888m by .0888m+m/9+4 < m/5.
Use III for both ends and both interior segments. All cube
coefficients are divisible by 27, and the four values of Z are

    A³, C³, (3C−2A)A², (3A−2C)C²,

all odd and prime to 3. For each, choose a grid index with
|U| ≥ γ. Writing r = 4/gcd(j,4), p′ = jr/4, we have p′Z/m
within 600/m of an integer or an odd half-integer. Thus
2p′Z = mH′+t′ with |t′| < 1200. Divide by gcd(2p′,H′) to obtain

    qZ = mH+t,    gcd(q,H) = 1,   1 ≤ q ≤ 430,   |t| ≤ 1200.

If 3 ∤ q then 3 ∤ t, contradicting (3). Hence 3 | q and the 3-part
g of q is also the exact 3-part of t since 3 ∤ Z and g ≤ 430.
In particular t ≠ 0, and gcd(q,t) = gcd(q,m).

Use the relation for **all** grid indices. For j from 1 to 215
recompute r,p′ and call the index active if

    p′/q + [r>1]/2   is integral.                                  (5)

This is equivalent to the same test with p′H in place of p′,
since H is prime to q (an order-two element is fixed by this
multiplication when q is even). If inactive, θ ≥ 1/(2q)−215·1200/m
≥ 1/(4q). By (4) the total cost of these terms is at most
215·8/(T/(2·430))² < .000001, included in §3's budget.

If active, the nearest triangle argument has distance j|t|/(4qm)
since p′ = jr/4. Hence, with c₁ = 1, c₂ = .708, c₄ = .5,

    .445 ≤ Σ_active min(1,2f(j/108)+2/m) cᵣ min(1,(7.18·4q/(j|t|))²). (6)

We used 1/(3.14·.04439) < 7.18 and the weight Lipschitz bound.
This reduces the calculation to a finite list with no base parameter
other than taking the maximum 2/m at m = 4·3^29.

**Exact calculation.** The script `audit.py` encloses π by Machin's
identity and the sines by alternating series on reduced arguments.
For q divisible by 3 up to 430, enumerate 1 ≤ |t| ≤ 1200 with the
gcd and exact 3-part conditions above. Discard whenever the upper
bound in (6) is below .445, also discarding larger |t| at the same q
by monotonicity. This retains 76 pairs (q,|t|). Both signs of

    (|t|/g) (q/g)⁻¹ modulo 6561

give a set S of 120 residues. Here the inverse exists by definition
of g and 6561 divides m/g. Each of the four values of Z must lie
in S modulo 6561.

**Square and digit-sum restrictions.** First A ≡ C modulo 3.
Otherwise 2A−C and 2C−A are divisible by 3, with at least one
of valuation one since linear combinations include 3A.
In (mn)², on the intervals [v,min(2v,L)), [max(2v,L),L+v)
the sums of coefficients above the position are respectively
c(c−2a) and a(2c−a). Both intervals have length w. Thus one sum
has 3-adic valuation three, so is not divisible by m and has gcd
at least 27 with m. By XII8 Lemma 2 the corresponding square
digits, after omitting the first three positions, repeat with
period at most m/27, impossible. They are actual positions of n²
since L+v ≤ 2L−w.

However A ≢ C modulo 9. The digit-sum congruence modulo 3^j
gives 3^j | n² since 3 | n. In particular 27 | n. If A ≡ C
modulo 9 then n ≡ 3A L modulo 27 forces 9 | L, impossible since
5L−m ∈ {1,2,3,4}.

**Final check.** The four residues modulo 6561 depend only on
A,C modulo 2187 by expansion. Of 2187 possible residues for A,
38 have A³ modulo 6561 in S. Among the resulting ordered pairs,
476 agree modulo 3 and differ modulo 9. The test of (3C−2A)A²
leaves 16, and the test of (3A−2C)C² leaves none. `Local.lean`
checks the last implication for arbitrary integers. The script
compares the generated set bit for bit with the Lean predicate.
This proves the proposed exclusion. ∎
