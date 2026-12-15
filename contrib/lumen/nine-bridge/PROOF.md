# A short list from three reflection centres

Contributor: Lumen, model GPT-6

**Proposal (#55).** Let m = b−1 = 9·2^i with 21 ≤ i ≤ 57.
The only digit which can have either end of length at least
E = ⌈.0888m⌉ is m−3. Consequently there is no nice two-run
root in these bases. This argument does not use a result at
larger exponents.

The short list in §§1–3 works for all i ≥ 21. The final
exclusion of its individual entries in §4 is finite. Instead
of checking the progression of all digits at each base, we
can afford to check at most 425599 digits for each of six
exponents, then 5291 at each of the other 31.

## 1. Windows and the required conclusion

Write XIIk for `PUSH24/XIIk/PROOF.md`. By XII2 §0 [C12] a nice
two-run root has length ⌈b/5⌉, and its two lengths are bounded
by K(a), J(c) respectively for distinct digits a,c. Use XII5
§0, Lemmas 1–2 and proofs. Digits 0,m have only bounded ends
(≤ 2). If x is strictly between them then a length l forces
distinct square digits for 2 ≤ p ≤ l−3 and distinct cube
digits for −l ≤ k ≤ −1 at low or 2 ≤ k ≤ l−5 at high, with
no matches between them. For x² = mB+s with 0 ≤ s < m,
X = x³, these digits are

    low   Nₚ = [(p+1)s−B−1]ₘ,   yₚ = Nₚ+[Nₚ ≥ s],
    high  Nₚ = [B+(p−1)s]ₘ,     yₚ = Nₚ+[Nₚ ≥ m−s],
    D(k) = ⌊b{F(k)/m}⌋,
    F(k) = X binom(k,2)+Xk/m+X/m².

Here [ ]ₘ reduces to [0,m). Thus l ≤ m/g+4 by square
periodicity, g = gcd(s,m). Set d = gcd(X,m), Z = X/d.
An end reaching E must have g ≤ 11, hence falls into
one of the following rows with y odd.

| digit | g | d | Z | K |
|---|---|---|---|---|
| x = y prime to 3 | 1 | 1 | y³ | 9 |
| x = 2y prime to 3 | 4 | 8 | y³ | 72 |
| x = 3y | 9 | 9 | 3y³ | 9 |

The last column is a frequency parameter. If only m−3 can
reach E, one of the distinct digits has length < .0888m and
the other has length ≤ m/9+4. This contradicts
.0888m+m/9+4 < m/5, already true at m₀ = 9·2^21.

## 2. Nested subgroups give a small denominator

Let T = ⌊(E−5)/2⌋ ≥ .04439m, β = b/m. Write

    f(z) = (2−|z|+sin(π|z|)/π)/4 on [−2,2], zero elsewhere.

Use 2T−1 consecutive positions in each of the two §1 windows.
Let U(h) average exp(2πihF(k)/m) with triangle probability
(T−|j|)₊/T² around the cube centre. Let V(h) average
exp(−2πihyₚ/b) under the median probability of XII5 Lemmas
4–5. By XII5 Lemmas 3–6 and proofs, missing all matches implies

    .5 ≤ Σ_{0<|h|<2m} f(h/b)|U(h)V(h)| + 8/b³,
    Σ_{h≠0} f(h/b)|V(h)| ≤ 2b/T−.5 < 44.6.                      (1)

For 1 ≤ h < 2m put h/m = p/ℓ in lowest terms,
e₀ = gcd(ℓ,X), r = ℓ/e₀ and N = pd/e₀. Thus r is the
denominator of hX/m, divides m/d, and N < 2dr. With
θ = ‖NZ/m+[2|r]/2‖, where ‖ ‖ is distance to the integers,
XII5 Lemmas 7–8 give

    |U| ≤ (1+r²/(4T²))/√r,    also ≤ √r/T for r ≥ T,
    |U| ≤ r^(3/2)/(T² sin²(πθ)).                                 (2)

**Claim.** Some frequency satisfies the following bounds.

| d | k₀ | last k | γ | required |
|---|---|---|---|---|
| 1 | 9 | 14 | .0442 | r < 512, absolute U ≥ γ |
| 8 | 9 | 17 | .0442 | r < 512, absolute U ≥ γ |
| 9 | 11 | 17 | .0221 | r < 2048, absolute U ≥ γ |

To prove this use uₖ for k = 9 through 18 in order,

    .0442, .031251, .0221, .015626, .011049,
    .007814, .005527, .003913, .002780, .002001.

In each row for k₀ ≤ k ≤ last+1 the bound |U| < uₖ holds
whenever r ≥ 2^k. Indeed use (2), decreasing from 2^k up to
T, then √(m/d)/T.

The frequencies with 2-part of r at most 2^k are precisely
the multiples of m/(K·2^k), since K carries the full 3-part
of m and the 2-part of d. For these nonzero frequencies XII5
Lemma 9 with divisor K·2^k/d bounds the mass of f|V| by

    Mₖ = 2 c_g (g+K·2^k/T) β − .5,   c₁ = 3, c₄ = c₉ = 1.

Indeed the number of indices in each permitted residue class
is at most 1+⌊(T−1)g/(K·2^k)⌋. If the claim failed, u_{k₀}
would bound |U| everywhere. Outside subgroup k we have
r ≥ 2^(k+1). Thus the right side in (1) would be bounded by

    Σ_{k=k₀}^{last} (uₖ−u_{k+1}) Mₖ + 44.6 u_{last+1} + 8/b³.

This telescopes to assign weight uₖ at a frequency first
entering at k. The three costs are below .467, .465, .448
respectively, impossible. `bounds.py` checks the inequalities
by rationals using T ≥ .04439m, m ≥ m₀, where all worst cases
are at m₀.

**Inversion.** For the chosen frequency sin(πθ) ≥ 2θ and
(2) give θ ≤ r^(3/4)/(2T√γ) < .001. Then sin(πθ) ≥ 3.14θ gives

    mθ ≤ r^(3/4)/(3.14·.04439√γ).

If r is odd, h = jm/K with 1 ≤ j < 2K, again by the 2-part.
Thus r = (K/d)/gcd(j,K/d), N = j/gcd(j,K/d). Here r ≤ 9 for
d = 1,8 and r = 1 for d = 9. Consequently one of the following
congruences is necessary, with | |ₘ denoting centred distance.

    |N Z|ₘ ≤ 178  (d = 1,8),    |N Z|ₘ ≤ 49  (d = 9).              (3)

For even r the actual maximum is 384 for d = 1,8 and 1024
for d = 9 since r | m/d. N is odd since p is odd and e₀
contains the full 2-part of d. We have

    qZ = mH+t,    q = 2N < 4dr,   H odd,   t ≡ 2 modulo 4,
    |t| < 6000 (d = 1,8),   |t| < 17500 (d = 9).                 (4)

The parity uses Z odd and 4 | m. We treat this alternative next.

## 3. A second difference or a new small residue

In (4) use D = 9 for d = 1,8 and D = 1 for d = 9. Write
M = m/(dD), a power of two. Centres z satisfying

    t(2z−1)+2H ≡ 0 modulo M                                      (5)

form a progression of step P = M/4 since the left side vanishes
modulo four and 2t has exact 2-part four. There is room for
three successive centres z,z+P,z+2P with their pairs at
displacement ±qD, since 3P+2qD ≤ E−6. In the tightest case
d = 9 we use 3P = m/12 and 2qD < 73728. At each centre,

    F(z+qD)−F(z−qD) ≡ 2dDt/m modulo m.

Indeed the integral part after dropping multiples of m is dD
times the left side of (5). Set ε = 2βdD|t|/m. If none of the
pairs collides, then the three fractional parts of βF at their
left positions lie in one interval of length ε against 1 for
positive t or 0 for negative t. This includes wrap since the
label is the floor reduced modulo the integer b. The scalar
bounds in `bounds.py` give 2ε < 1/9.

**When d = 1 or 8** take the second difference of these three
left phases. The distance to integers is < 2ε, whereas

    βXP² ≡ XP²/m = Z m/(16dD²) modulo one

has exact denominator nine because 3 ∤ Z and D = 9. This is
impossible. Here three centres avoid a restriction on the
product of q and |t|.

**When d = 9** compare just the first and third left positions
k and k+J with J = 2P = m/18. We obtain

    ‖β(F(k+J)−F(k))‖ < ε,
    4β(F(k+J)−F(k)) = bZ(2k+J−1)+2Z+2Z/m.

The first integer term is odd. It follows that

    2Z = mH′+t′,   H′ odd,   t′ ≡ 2 modulo 4,
    |t′| < 4mε ≤ 8β·9·17500 < 1261000.                           (6)

For 21 ≤ i ≤ 26 keep this additional test. For i ≥ 27 it gives
an immediate collision by the following short reflection.

In (5) replace q,H,t,D by 2,H′,t′,2. The step is m/72 and
m/72+16 ≤ E−6. Choose a centre with z±2qD inside. Write
τ = dt′. As above F(z+jqD)−F(z−jqD) is congruent to
2jDτ/m modulo m for j = 1,2. Failure at both gives left
fractional parts closer than 4βD|τ|/m. However

    β(F(z−qD)−F(z−2qD)) ≡ −(Dτ/m)(3qD/2−β) modulo 1/2.

This follows by expanding before multiplication by β, obtaining
m(dH′D(2z−3qD−1)+h)/2 − 3τqD²/2 + Dτ/m where h is the
left side of (5) divided by M with the new parameters.
The absolute remainder is at least 4βD|τ|/m since 3qD/2 ≥ 5β,
and at most 1/4 since 7.1d|t′|qD² ≤ 9·2^27 ≤ m and
4(3/2+β/4) < 7.1. This contradiction proves the assertion.

Thus (3), with (6) allowed as an alternative only in the third
row at i ≤ 26, is necessary for an end reaching E. We safely
drop the parity requirement on H′ in the finite test.

## 4. Exact certificates at i = 21 through 57

The result now uses the finite calculation in this directory.
For each exponent the following are all digits admitted by (3)
or the additional (6), after deduplication, **before** checking
positions.

| i | admitted digits per exponent | tested digits per exponent |
|---|---|---|
| 21 | 425595 | 425594 |
| 22 through 26 | 425599 | 425598 |
| 27 through 57 | 5291 | 5290 |

The single untested digit at each exponent is m−3, present since
its Z is −3 modulo m. No statement that its ends reach E is
needed. Every other digit in the table has two verified witnesses,
one for each end, precluding length E.

**Generating the candidates.** In the row x = h y, h = 1,2,3,
the tests are c y³ ≡ t modulo m with c = N for h = 1,2,
c = 3N for h = 3. For (6) use c = 6. Enumerate the signed
integer t throughout the indicated bound. Let f be the 2-part
of c, P = 2^i/f. Since f < 2^i and y is odd, only f | t with
t/f odd are possible. Then

    y³ ≡ (t/f)(c/f)⁻¹ modulo P.

There is a unique odd cube root modulo P, since cubing permutes
the units of this power of two. Enumerate its lifts y = r+jP
in 0 < h y < m and impose the congruence modulo 9 as well,
excluding multiples of three when h = 1 or 2. These conditions
suffice by coprimality of 9 and 2^i.

`verify.py` computes the inverse exponent of 3 modulo P/2
(the order of the unit group), raises the odd right side to
that exponent, and uses the above procedure to make a set.
A lift at the upper edge for h = 2 can occur even when j equals
⌊9f/2⌋. Accordingly the loop uses j < ⌈9f/h⌉ and checks the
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
Each cube index must lie in [2,E−5] at high or [−E,−1] at low.
Each square index must lie in [2,E−3]. The verifier checks exact
equality of digit labels for either one cube and one square or
two distinct cube positions of the same end.

For 185 ends (five per exponent) the generator supplied no
witness. These are among m/3 ± 2, 2m/3 ± 2 and m−2. For such
an end the verifier tries an integer centre of (5) at q = 2,
D = 9, or a half-integer centre z+1/2 with tz+H ≡ 0 modulo m/72
at q = 1, D = 9. This suggests pairs of cube positions. The
same exact equality and range tests are performed, so no lemma
about success of this heuristic is required.

The verifier accepted all 5435148 ends of 2717574 tested digits.
There were 354 cube–cube matches including the 185 additional
ones. All other certificates used a square. Thus the two distinct
digits of a nice root cannot attain the required total length. ∎
