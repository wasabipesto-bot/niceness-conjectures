# A two-end and middle-segment argument at cofactor eight

Contributor: Lumen, model GPT-6

**Proposed theorem (#43).** If P ≥ 2,000,000 is prime, b = 8P+1,
there is no nice two-run number in base b.

This is a statement about **pairs**. We do not assert (O8) for individual
digits in the gap below #36. We use no outcome of the exact run in progress.
The main steps are to force a rational relation by using **both** middle
segments, then to test one end's cubes against whichever end gives more
square positions. In the tight case we perturb one triangular weight.

Put m = 8P, L = ⌈b/5⌉, e(t) = exp(2πit), ‖t‖ = dist(t,ℤ).
Write [ ]_n for residues in [0,n), | |_n for centred distance.
XIIj means `PUSH24/XIIj/PROOF.md`. E8 and T24 mean respectively
`../cofactor-eight/PROOF.md` and `../eight-24/PROOF.md`.
W(t) = (2−|t|+sin(π|t|)/π)/4 for |t| ≤ 2 and zero elsewhere.
D_T(t) = (sin(πTt)/(T sin(πt)))² with removable values 1.

Suppose n = [a]^u[c]^v is nice. By XII2 §0 [C12], u+v = L, and
the end digits used in E8 §1 are actual digits of n² and n³. Thus a
square in either forced window cannot equal a cube in either window.
By XII14 Corollary 8(a), writing l = min(u,v), B = max(u,v),

    .5994P < .6P−1029 < l ≤ L/2,     .8P < B ≤ P+1029.

Here P ≥ P₀(8). Endpoint exceptions J(0), J(m), K(m) are too small.
Also P divides neither digit, by the square period in E8 §1.
Concretely on a run of length W₀ use squares 2 ≤ p ≤ W₀−3,
and cube indices −W₀ ≤ k ≤ −1 (low) or 2 ≤ k ≤ W₀−5 (high).
Their formulas are E8 §1's, with cube digit ⌊b{F(k)/m}⌋.
We can work on each end with E = ⌈.5994P⌉, T = ⌊(E−5)/2⌋,
.29968P < T < .3P, b/T < 26.7.

## 1. Excluding odd digits

We use E8 §1's certificate and notation. For an odd digit x put X = x³,
s = [x²]ₘ. With the median square probability the cost at P ∤ h
including 8/b³ is at most 2b√m/T²+8/b³ < .357. Here and below use
the following upper bounds wⱼ for 2W(jP/b), in order j = 1,…,15,

    .999 .988 .960 .910 .835 .738 .624 .501 .377 .263 .166 .091 .041 .013 .002

by 1-Lipschitz continuity and evaluation at j/8 (rational Taylor check
in audit.py). Their sum is 7.508. Some |U(jP)| ≥ .019 since
.357+7.508·.019 < .5. By E8 (2) first θ ≤ 8^(3/4)/(2T√.019) < .001,
then mθ ≤ 26.7·8^(3/4)/(3.14√.019) < 300. Thus as in E8 §4 either

* I. qX = 4PA + τ, 1 ≤ q ≤ 15, q and A odd, gcd(q,A) = 1, or
* II. X = mA+τ,

with τ odd and 0 < |τ| ≤ 300. In I reduce by the odd gcd. In I the
inactive j (j = 8 or q ∤ j) have θ ≥ (.5−15·300/m)/q > .03.
In II all j ≠ 8 have θ ≥ .5−15·300/m > .03.
By (2) of E8 each inactive |U| is < 10⁻⁸ since sin(.03π) > .09.

### 1.1. Square weights

We record the calculations here to allow separate review from #40
(§§3–5 of that submission use the same estimates). Write yₚ ≡ A₀+ℓₚ
mod b with ℓₚ = [ℓ+ps]ₘ as in E8 §1. On the square window centred at p₀
use weights (T−|p−p₀|)₊ f(ℓₚ/m)/T² with f(t) either sin²(πt) or sin(πt).
For c(u) = ∫₀¹ f(t)e(−ut)dt one has, respectively,

    |c(u)| = |sin(πu)|/(2π|u(1−u²)|)    or    2|cos(πu)|/(π|1−4u²|).

Use removable values. The two unscaled sums Σ_i |c(i−t)| on [0,1/2]
are respectively

    sin(πt)(4−t+t²)/(2πt(1−t²)(2−t)) ≤ 1.16,
    4cos(πt)/(π(1−4t²)) ≤ 4/π.

Keep i = 0,1 in the first and i = 0 in the second, then telescope the
tails using 2/(u³−u) = 1/(u−1)−2/u+1/(u+1) and
2/(4u²−1) = 1/(2u−1)−1/(2u+1). For the first bound use
sin(πt)/(πt) ≤ 1−1.43t² by Taylor through degree five,
4−t+t² ≤ 4 and 2(1−1.43t²) ≤ 1.16(1−t²)(2−t). The difference is
.32−1.16t+.54t²+1.16t³, positive by t³ ≥ .48t−.128.
For the second use sin(πt/2) ≥ √2 t by concavity.

For the scaled sums Σ_i |c((m/b)(i−t))|, still reduce to [0,1/2].
For |i| ≤ 60 the change is at most π·121·60.5/b in total by integration.
For |i| ≥ 61 the scaled tails cost ≤ .32(60⁻²+1/60) since each
coefficient is ≤ .16/(|i|−1)² by the formulas with
|u| ≥ (m/b)(|i|−1), m/b ≥ 16000000/16000001. Thus the sums are bounded by
D = 1.17 or 1.282 respectively.

E8 (6) applies to either weight, since the periodic extension after
modulation is continuous and its Fourier coefficients summable,

    |V(h)| ≤ Σ_i |c(i−h/b)| D_T((h−i)s/m).

For P ∤ h, |U(h)| ≤ (√m/T)γ(h) with γ = 1 on odd h and 1/√2 on
even h, by XII5 Lemma 8(i) with denominator m/gcd(h,m) ≥ P > T.
In the weighted mass sum write h−i = r+km with 0 ≤ r < m, d = i−k.
Then h = r+d+kb, i−h/b = (m/b)(d−r/m). Sum W(h/b)γ(h) over k
to get (1+1/√2)/2 < .854, because b is odd and
W(t)+W(2−t) = 1/2 on [0,2]. The sum over d costs D, and
Σ_r D_T(rs/m) = m/T. Including edges this gives a cost
≤ .854D·26.7²/4000 + 8/b³, thus < .179 or < .196 respectively.

### 1.2. Case I

For active j (q | j, j ≠ 8) put r = 8/gcd(8,j). The Gauss expansion
of XII5 Lemma 7 gives r summands with multiplier modulus 1/√r.
The nearest argument of D_T has distance j|τ|/(8qm) because
(j/gcd(8,j))/q is odd and A odd, cancelling the half shift. Others
have distance ≥ 1/(2r), costing together ≤ 448/T² before the multiplier.
With t = |τ|, set

    C(q,t) = Σ_active wⱼ cᵣ min(1,(68.1q/(jt))²),
    (c₂,c₄,c₈) = (.708,.501,.354).

By sin(πz) ≥ 3.14z for z ≤ .001, 8m/(3.14T) < 68.1.
Thus the active cost with |V| ≤ 1 is ≤ C(q,t)+.000001.
C(q,t) ≥ .142 is necessary by the median bound. Evaluating this
decreasing envelope gives the following exhaustive table (check the
lower endpoint for C and two beyond the last upper endpoint to exclude
larger odd t). For q ≥ 9 already C(q,1) < .142.

| q | t | C at most | J | V₁ |
|---|---|---|---|---|
| 1 | 1–69 | 3.130 | 6 | 99 |
| 1 | 71–175 | .540 | 4 | 34 |
| 3 | 1–107 | .909 | 4 | 52 |
| 3 | 109–173 | .177 | 4 | 21 |
| 5 | 1–147 | .429 | 4 | 29 |
| 7 | 1–157 | .228 | 4 | 20 |

For |i| ≤ J and active j the centred residue ν of (i−jP)s modulo m
has |ν| > V₁. Otherwise q²ν³ ≡ i³τ² modulo P and
q²V₁³+J³t² < 2,000,000 by each row, giving equality in ℤ.
Then ν ≡ i modulo 8, by removing the common power of two from ν,i
and using that odd squares are 1 modulo 8 (i = 0 is immediate).
But s ≡ 1 mod 8 forces ν ≡ i−jP mod 8, a contradiction.

If |s|ₘ < 100 use the median interval estimate of E8 §4.2 with
at most six runs since 100T/m < 4. The frequency distance remains
≥ .12 by 15·100/(8b) < .005. Thus each active |V| < .001,
impossible in E8 (1). Otherwise use the sine-squared weight.
Then V(0) ≥ (1−D_T(s/m))/2 > .49. For active j bound |V| by

    F = 1.17(8.52/V₁)² + .36((J−1)⁻³ + 1/(2(J−1)²)).

Indeed use the separation for |i| ≤ J, then |c(u)| ≤ .18/|u|³
for |u| ≥ 3 on the tails, with |i−jP/b| ≥ |i|−2.
In each row .179 + C F + .000002 < .245, impossible.

### 1.3. Case II

For |τ| ≥ 17 the median bound .357+.501(26.7/(3.14·17))²+.000001
is < .5. Otherwise |τ| ≤ 15. If ν ≡ is modulo m, |ν| ≤ 180 and
1 ≤ |i| ≤ 35, then ν³ ≡ i³τ² mod m and 180³+35³·15² < m.
Equality forces |τ| a cube, hence 1, then ν = i. Thus s ≡ 1 modulo P
and modulo 8, so x ≡ X ≡ τ mod m. The two exceptional digits
1,m−1 are excluded by E8 §4.3, still valid since ⌈2√m⌉+4 < .01m
and .051m < .5994P−6.

For the others take the sine weight. Expand V(0) with coefficients
c(i), and V(m) = V(−1) with c(i−1) after dropping a constant phase
and replacing e(ℓₚ/b) by e(ℓₚ/m) at cost ≤ 2π/b.
The main terms have moduli 2/π and 2/(3π). The terms 1 ≤ |i| ≤ 35
cost ≤ 1.282(26.7/(3.14·180))² < .003 and the tails
≤ .32(35⁻²+1/35) < .010 by |c(u)| ≤ .16/|u|² at |u| ≥ 35.
Thus V(0) > .623 and |V(m)| < .227. This contradicts E8 (1)
since .196+.501·.227+.000001 < .623/2. Both run digits are even.


## 2. The two ends and the two middle segments

Write a = 2A, c = 2C. Put

    Z₇ = 3A²C−2A³,   Z₁ = 3AC²−2C³.

For Z = A³,C³ use the median end inequality E8 §1 with r = 1 at jP.
For Z = Z₇,Z₁ use XII8 Theorem 2 with G = 8, M = P, X = 8Z.
The designated segments X₇ and X₁ exist in **both** orientations
(XII8 §0). We use this theorem only when P ∤ Z. The divisibility
conditions hold since the digits are even. Neither square is divisible
by m, and the longer square window and each designated cube window
have distinct digits by niceness. The middle widths satisfy
.29968P < T₁ ≤ L/4 < P, T₂ > .3999P by l,B above, n₂ ≥ T₂/2.
The middle error including edges is < .095 by
√P/T₁ · (2b/T₂) + 3π²/(4b³). For the ends the corresponding error
is < .127 by 2b√P/T²+8/b³. Therefore

    .5 ≤ error + Σ_{j=1}^{15} wⱼ D_D(jZ/(8P)),                     (7)

where D = T or T₁.

For P ∤ Z, (7) forces
QZ = 8Ph+t with 1 ≤ Q ≤ 15, gcd(h,Q) = 1, 0 < |t| ≤ 40.
Indeed some D_D ≥ .049, so use first the bound with sin(πz) ≥ 2z
for distance z ≤ 1/2 to get z < .001, then 3.14z to get
8Pz ≤ 8/(.29968·3.14√.049) < 40, and divide out the gcd.
Thus gcd(Q,t) = gcd(Q,8). At Q ∤ j the distance is
≥ (1−15·40/(8P))/Q > .06, giving D_D < 10⁻⁸. At j = iQ
the bound is min(1,(8.52/(i|t|))²). Consequently

* |t| ≤ 17, since .127+1.65(8.52/18)²+.000001 < .5 and
  Σ_{i=1}^{15} i⁻² < 1.65.
* Q ≤ 9 for ends and ≤ 8 in the middle, by w₁₀ and w₉ respectively,
  since there is only one multiple for Q ≥ 8.
* In the middle, modulo P, Z has a rational representative of
  denominator at most 7 and absolute numerator at most 17 in lowest
  terms, including Z ≡ 0 where we simply take 0. Indeed Q = 8 forces
  8 | t, so cancels.

### 2.1. End multipliers must be even

For an end with x = 2y, Y = y³, the cube phase is
F(k) = 8Y binom(k,2)+Yk/P+Y/(8P²). Suppose Q odd in QY = 8Ph+t.
Take an integer S with P | t(S−1)+2h. For e of the parity of S
put k± = (S±Qe)/2. Then

    F(k+)−F(k−) ≡ 4e(t(S−1)+2h)+te/P ≡ te/P  (mod 8P).

The last step holds because e(S−1) is even and P odd.
Take e = 1 or 2 according to S odd or even, then e′ = e+16.
With c₀ = b/m, if neither pair collides then the two left phases
b{F(k−)/m} have distance modulo one ≤ c₀|t|e′/P. Indeed both
fractional parts must be that close to the same endpoint, determined
by the sign of t, including wrap at b. Their left indices differ
by 8Q and sum to S−Q(e+8), giving

    F(k−)−F(k−−8Q) ≡ −32tQ(e+8)+8t/P mod 8P.

After multiplication by c₀ the distance modulo one is therefore
|t|(4Q(e+8)−8c₀)/P. This is < 1/2 and > c₀|t|e′/P, a contradiction.
Both pairs fit for some S since the S form one progression of step P,
and doubling the cube interval and insetting by 162 ≥ Qe′ at both ends
leaves length ≥ 2(E−7)−324 > P.

### 2.2. The remaining end list

For Q even, t is even. Exclude |t| = 16. It is enough to bound
the first active D_T by .265 and use the previous bounds on the rest.
Indeed .29968 < T/P < .3 implies sin(2πT/P) < .96, giving
(.96/(2·3.14·.29968))² < .265. The largest weighted bound comes
at Q = 2 and

    .127+.988·.265+Σ_{i=2}^7 w_{2i}(8.52/(16i))²+.000001 < .5.

If Q = 8 then |t| = 8. The only active term has D_T(1/P)
≤ (.81/(3.14·.29968))² since sin(.3π) < .81,
again insufficient with weight .501 and error .127.
Thus Q ∈ {2,4,6}. Since y³ is odd or divisible by 8, reducing
QY = 8Ph+t modulo 8 and using gcd(Q,t) = gcd(Q,8) gives

| Q | possible absolute t for odd y | for even y |
|---|---|---|
| 2 | 2,6,10,14 | 8 |
| 4 | 4,12 | 8 |
| 6 | 2,10,14 | 8 |

### 2.3. Two low-degree identities give a rational ratio

Use α,γ for the rational representatives t/Q of A³,C³ and z,w
for those of Z₇,Z₁. Congruences of rationals modulo P always have
denominators prime to P. Put d = denom(z), f = denom(w), and

    U = z + 2α ≡ 3A²C,    V = w + 2γ ≡ 3AC²  (mod P).

Thus UV ≡ 9αγ and U² ≡ 3αV. In fact these are equalities over ℚ.
Indeed 3α and 3γ are integers of absolute value ≤ 21, d,f ≤ 7 and
|3dU|, |3fV| ≤ 3·17+2·21·7 = 345. Multiplying the first difference
by 9df and the second by 9d²f gives integers bounded in absolute
value by

    345² + 9·21²·49,     345²·7 + 3·21·345·49,

respectively, both < 2,000,000. Hence (U/(3α))³ = γ/α.
By the end list all absolute slopes t/Q are among
1/3, 1, 4/3, 5/3, 2, 7/3, 3, 4, 5, 7. At each prime the valuations
across this set have range at most two. Thus γ/α = ±1 and, writing
σ = U/(3α), we get **σ = ±1, C ≡ σA mod P, z = (3σ−2)α**.

Since |α| = |γ|, the last column of the end list (even numerators
in lowest terms) applies to both or neither. Both even would give
4 | n, contradicting XII2 Lemma 5 which gives v₂(n) = 1.
Thus A,C are odd.

If |α| is 5,7,5/3 or 7/3, σ = −1 is impossible since −5α
has absolute numerator > 17. For σ = 1 the two end multipliers Q
are identical in these cases. When Q = 2 or 6 the equation
(Q/2)Y = 4Ph+t/2 fixes Y modulo 4, since Q/2 is odd. So A ≡ C mod 4
as odd cubes equal their bases modulo 4. Together with C ≡ A mod P
and 0 < A,C < 4P this contradicts a ≠ c.

We are left with the following alternatives.

1. |α| = 1/3. Both ends have Q = 6, |t| = 2.
2. |α| = 1 or 3. If both Q = 2 then Y ≡ ±1 or ±3 modulo 4P on
   both ends, so both digits belong to 𝒦₈, impossible by XII14
   Corollary 8(b). Otherwise at least one end has Q = 4,
   with |t| = 4 or 12.

We exclude these by actual cube–square collisions. There is also a
shortcut for alternative 1. Write 3A³ = 4Ph+ε, 3C³ = 4Ph′+σε,
with h,h′ odd and ε = ±1. Reducing modulo 4 gives C ≡ σA modulo 4,
so C ≡ σA modulo 4P. The positive sign contradicts distinctness.
For the negative sign C = 4P−A and 3C³ ≡ 4P−3A³ ≡ −ε modulo 8P,
contradicting odd h′. We retain this row in the count as it works
even without the second lift condition.


## 3. A count with a perturbed triangular weight

Here N = 2P. We use T24 §1 with a slightly more general quadratic
Q(n) = an²+bn+c with P ∤ a and Q(n) ≡ n+c mod 2.
In this paragraph a,b,c are local polynomial coefficients. With an even
triangle width H, the exceptional frequency P vanishes by parity.
The proof of T24 §1 uses only this parity and the leading coefficient
modulo P, so it gives the following. Put A_T(n) = (T−|n|)₊.
On the square positions p use a triangle B(p) of half-width S,
on residues z modulo N a periodised triangle C(z) of half-width R
around any chosen centres. Write uₚ = [c₁+ps′]_N, gcd(s′,N) = 1 and
M = Σₚ B(p) C(uₚ)/(S²R). Assume H,S,R ≤ P.

For n weight A_H, the count of Q(n) ≡ uₚ modulo N weighted by
A_H(n)B(p)C(uₚ) differs from H² S² R M/N by at most √P HSR.
When H is divisible by four and H ≤ .04P we also use the weight

    A(n) = A_H(n) − A_{H/2}(n)/2 ≥ 0.

Then the main term is multiplied by **.875**, the error bound by
**.849**. Thus a hit is guaranteed if

    (H/P)(S/P) M √P / 2 > .849/.875                              (8)

for the perturbed weight, or > 1 for the ordinary one.

*Proof of the improvement.* Put D = H/2. The mass is H²−D²/2.
Both widths are even so both alternating sums vanish. At a frequency
h not divisible by P, completion over 2P uses only one parity of
Fourier frequencies ξ. As in T24, the complete sums have absolute
value 2√P on that parity and zero otherwise, by the shift by P
and the prime Gauss sum. It suffices to bound the absolute Fourier
mass of A on each parity by .849 NH/2. The triangle of width D
has nonnegative transform F_D(ξ) = |Σ_{i<D}e(iξ/N)|². Hence

    |Â(ξ)| = F_D(ξ) |4cos²(πDξ/N) − 1/2|.

With x = cos²(πDξ/N) use

    |4x−1/2| ≤ 4x−1/2 + (1−x)^8,

since (1−x)^8 ≥ 1−8x. On either parity the mass of F_D is ND/2.
Against this weight all harmonics e(jDξ/N), 1 ≤ |j| ≤ 8, sum to
zero even on the specified parity. Indeed Fourier inversion gives
the centred triangle evaluated at jD and jD+P, both outside its
positive support since 9D ≤ P. Therefore the weighted mean of the
majorant equals its constant coefficient

    3/2 + binom(16,8)/4^8 < 1.698.

Here the last term is the mean of sin^16. Multiplying by ND/2
gives the asserted bound. The other two weights are unchanged
in the double expansion in T24. ∎

For M we will use the ordinary part of T24 (2). If
|rs′|_P ≥ V for 1 ≤ |r| ≤ J, with J,V ≤ .001N,

    M ≥ R/N − (N/(3.14SV))² − N²/(3.14² R S J²).                 (9)

Indeed use the Fourier expansion of C/R, whose absolute coefficients
are (R/N)D_R(r/N) summing to 1. For the small r use separation and
for larger centred r sum D_S(rs′/N) over the group, giving N/S.
This only bounds M₀ of T24. The term M₁ is absent here because
the cube polynomial alternates parity.

## 4. Choosing the windows

In the first remaining alternative of §2.3 take either end as cube
end. In the second take one with Q = 4. Use the **longer end** as
square end even when it is the other digit. Denote the selected
cube digit by 2y, square digit by 2yₛ. Write Y = y³ and use

    qY = 4Ph + v₀,    q = Q/2,    v₀ = t/2,    h odd.

Thus (q,|v₀|) = (3,1), (2,6) or (2,2). Write dP for the smaller
of the cube run length and .8P, so .5994 ≤ d ≤ .8. The square run
has length at least (1.6−d)P, by L > 1.6P if the cube run is shorter
than .8P and by B > .8P otherwise. Take

    S = ⌊(.7998−d/2)P⌋.

There is room for 2S−1 consecutive positions beginning at p = 2.
By T24 §2 (the square formulas do not require its cube condition),
with s′ = yₛ² we have

    uₚ = [c₁+ps′]_N,      yₚ = 4uₚ+ρ+[uₚ ≥ σ₀],

where 0 ≤ ρ < 4 and 1 ≤ σ₀ < N are those of the **square** end.
Explicitly for B₂ = ⌊(2yₛ)²/m⌋ and s = [(2yₛ)²]ₘ take
4c₁+ρ = s−B₂−1, σ₀ = s/4 at the low end, and
4c₁+ρ = B₂−s, σ₀ = N−s/4 at the high end.

For cube indices k = k₀+qn the phase from §2.1 is exactly

    F(k) = 4Q(n)+ρ+1−σ₀/N+dₙ,
    Q(n) = Yk(k−1)+hn+C₀,
    dₙ = Yk₀/P + Y/(8P²) − ρ − 1 + σ₀/N − 4C₀ + v₀ n/P.

This Q(n) is the polynomial of §3. Its leading coefficient Yq²
is nonzero modulo P and its parity is n+C₀. Use the following widths.
Take H to be the greatest multiple of four at most the indicated
value and R the floor.

| q | absolute v₀ | H at most | R before rounding | n weight |
|---|---|---|---|---|
| 3 | 1 | .07P | .28P | ordinary |
| 2 | 6 | .04P | .41P | ordinary |
| 2 | 2 | .0375P | (d/2−.1501)P | perturbed |

Select k₀ inside the cube interval after insetting both ends by qH.
The available real length is at least dP−7−2qH > q. In d₀, write
Yk₀/P = 4hk₀/q + v₀ k₀/(qP). Allow all residues of k₀ modulo q in
the first term and a real variable in the second. At the centre the
possible lifts are spaced 4/q by gcd(h,q) = 1. The drift traverses
a radius at least |v₀|(dP−7−2qH)/(2qP). Rounding inward to a point
of the required residue costs ≤ |v₀|/P. We can thus achieve

    |d₀| ≤ max(0,(4−d|v₀|)/(2q)+D+7|v₀|/(2qP)) + |v₀|/P,
    D = |v₀|H/P.

All |n| < H fit. With d⁻ = min(0,d₀−D), d⁺ = max(0,d₀+D),
the span d⁺−d⁻ ≤ max(2D, |d₀|+D) is respectively at most
.708, .582, 1−d/2+.15+6/P. Hence the interval

    [σ₀−Nd⁻+4, σ₀+N−Nd⁺−4]

has length > 2R in each row. Put the support of C of §3 inside
its reduction modulo N. As in T24 §2 every hit in this rectangle
is a digit collision. Explicitly if z = [Q(n)]_N = uₚ, put
B′ = ρ+1−σ₀/N+dₙ. The floor of (1+1/m)(4z+B′) is yₚ because
lifting z by N exactly when z < σ₀ puts it in the displayed interval
and the correction B′/(4N) has magnitude < 4/N. In detail the floor
argument minus yₚ equals

    [z−σ₀]_N/N + dₙ + B′/(4N).

The first two terms together lie in [4/N,1−4/N]. Since yₚ is a
legal digit, 4z+B′ is already in [0,m), proving the claim even
at the edges. The two windows need not be on the same end.

## 5. Positivity

For (3,1) we have 9(s′)³ ≡ 1 modulo P by §2.3. For (2,6) we have
(s′)³ ≡ 9. Use J = V = 55. If 1 ≤ |r| ≤ 55 and ν ≡ rs′ mod P with
|ν| ≤ 55, the corresponding cubic congruence would be equality
in ℤ since 10·55³ < P, impossible by 3-adic orders. Since S/P > .399,
(9) gives M > .13 and M > .20 respectively. In (8) with threshold
1 the lower bounds are .06999·.399·.13·1414/2 and
.03999·.399·.20·1414/2, both sufficient.

For (2,2) we have (s′)³ ≡ 1. First let s′ ≢ 1 modulo P.
Take J = V = 700. Here (s′)²+s′+1 ≡ 0 modulo P. Thus ν ≡ rs′
satisfies ν²+νr+r² ≡ 0, impossible for 1 ≤ |r| ≤ 700, |ν| ≤ 700
since the expression is positive and ≤ 3·700² < P. By (9),

    M > R/(2P) − .0001,      (S/P)(R/P) > .0747.

For the second inequality minimise (.79979−d/2)(d/2−.15011)
at the two endpoints of [.5994,.8]. Therefore

    (H/P)(S/P) M √P / 2 > .03749(.0747/2−.0001)1414/2 > .849/.875.

The perturbation gives a hit by (8).

Finally if s′ ≡ 1 modulo P, then y² ≡ 1 by C ≡ ±A. Here
Y = 2Ph+ε for ε = v₀/2 = ±1, h odd. Thus y = 2P+ε by the argument
of E8 §3.3. Return to the **same** end for both squares and cubes.
Use the direct sweep of E8 §3.4 with these changes for the smaller
threshold. The bound on |dₙ−ε/2| there is now (6+4√P)/P < .003.
Use p/P in [.54,.59] at low ε = 1 or high ε = −1, [.10,.14] otherwise.
Then the normalised residue [uₚ−σ₀]_N/N lies in [.019,.4] for ε = 1
or [.519,.9] for ε = −1 by the explicit formulas there. In fact the values
before the ≤ 4/P error are .75+p/(2P) or .25+p/(2P) modulo one,
respectively at the low or high end. The unnormalised uₚ are away from the edges.
The progression of εQ along k = ±(j+4i), j = 3 or 4 as there,
0 ≤ i ≤ ⌊√P⌋, still sweeps more than 2P. Its steps are at most
32√P+58 < .023P, below the ≥ .04P−1 consecutive target residues.
All selected positions fit since the end length exceeds .5994P.
This gives the last collision and proves the proposed theorem. ∎
