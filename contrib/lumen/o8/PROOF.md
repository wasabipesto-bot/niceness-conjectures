# An individual end bound in the remaining cofactor-eight interval

Contributor: Lumen, model GPT-6

**Proposed result for #107.** Let P be prime, 1,890,000 ≤ P < 200,000,000,
m = 8P, b = m+1 and L = ⌈b/5⌉. Outside

    𝒦₈ = {x : gcd(x²,m) = 4, x³ ≡ ±8 or ±24 (mod 4m)}

every base-b digit x has J(x), K(x) < .5994P (only J at zero).
The last step in §5 is computed. See NOTES.md for the run record and
the outstanding independent check.

Since P₀(8) = 6216·8^(11/4) > 1,890,000 and
L−P−1029 > .6P−1029 > .5994P, this gives the remaining interval
of (O8) in XII14 §6. For P ≥ 200,000,000 use the .5999P bound of E8.
No estimate inside 𝒦₈ is required. Throughout we use **one end**.
In particular the pair theorem in B8 would not suffice.

Write XIIj for `PUSH24/XIIj/PROOF.md`, E8 for
[cofactor-eight](../cofactor-eight/PROOF.md) (C12.30), and B8 for
[eight-bridge](../eight-bridge/PROOF.md) (C12.34). We adapt their
one-end arguments. Rational margins below are checked by `audit.py`.

## 1. Forced positions and the Fourier bound

Set E = ⌈2997P/5000⌉ and suppose one end reaches E. Omit x = 0,m
by XII14 §1 [C12], since J(0) = 0, J(m) ≤ 1, K(m) = 2.
Write [ ]ₙ for the least nonnegative residue, | |ₙ for centred
distance and [condition] for an indicator. Put

    X = x³,   s = [x²]ₘ,   B = ⌊x²/m⌋,   C(k) = k(k−1)/2,
    F(k) = X C(k) + Xk/m + X/m²,    Z(k) = ⌊b{F(k)/m}⌋.

Use square digits yₚ with 2 ≤ p ≤ E−3. By XII5 Lemma 1 and the proof
of Lemma 2, as in E8 §1, all the following digits on the chosen end
must be distinct, including across the two powers.

* Low end J. Take Nₚ = [(p+1)s−B−1]ₘ, yₚ = Nₚ + [Nₚ ≥ s],
  and Z(k) for −E ≤ k ≤ −1.
* High end K. Take Nₚ = [B+(p−1)s]ₘ, yₚ = Nₚ + [Nₚ ≥ m−s],
  and Z(k) for 2 ≤ k ≤ E−5.

Here −k−1 counts from zero on the low end and k+1 from one on the high
end. This avoids the exceptional low square carry at p = 1 and uses
only the interior high positions after the possible one and two
leading zeros in the square and cube, respectively. In particular
P ∤ x, since otherwise the square period is at most eight.
In either square formula yₚ ≡ A₀+ℓₚ mod b with ℓₚ = [ℓ+ps]ₘ.
Indeed subtract the cut from Nₚ modulo m and add cut+1 modulo b.

Set T = ⌊(E−5)/2⌋. Then .29968P < T < .3P and b/T < 26.7.
Centre windows of length 2T−1 at p₀ and k₀ in the indicated ranges.
Use e(t) = exp(2πit), ‖t‖ = dist(t,ℤ) and

    w(i) = (T−|i|)₊/T²,   D_T(t) = Σᵢ w(i)e(it) = (sin(πTt)/(T sin(πt)))²,
    U(h) = Σᵢ w(i)e(hF(k₀+i)/m),    V(h) = Σₚ vₚ e(−hyₚ/b).

Take removable values 1 for D_T and nonnegative square weights
with V(0) ≤ 1. For W(t) = (2−|t|+sin(π|t|)/π)/4 on |t| ≤ 2 and
zero elsewhere, E8 §1 (XII5 Lemmas 3–6) gives

    V(0)/2 ≤ Σ_{0<|h|<2m} W(h/b)|U(h)V(h)| + 8/b³.                  (1)

This uses the missed-digit minorant at each square, with four edge
terms charged to 8/b³. The median probability of XII5 Lemmas 4–5
has Σ_h W(h/b)|V(h)| ≤ 2b/T. Let r be the reduced denominator of
hX/m. For P ∤ h we have r ≥ P > T and |U(h)| ≤ √r/T by XII5 Lemma 8(i).
The median cost here including edges is ≤ 2b√m/T²+8/b³ < .367.
For even x use r = P to get < .130.

The remaining positive frequencies have h = jP, 1 ≤ j ≤ 15.
Use the following upper bounds wⱼ for 2W(jP/b) in order, from
the 1-Lipschitz bound on 2W and the values at j/8.

    .999 .988 .960 .910 .835 .738 .624 .501 .377 .263 .166 .091 .041 .013 .002

Their sum is 7.508. Put β = jX/(8m), θ = ‖rβ + [2 | r]/2‖.
Here r divides 8. By XII5 Lemmas 7–8, as in E8 (2),

    |U(jP)| ≤ min((1+r²/(4T²))/√r, r^(3/2)/(T² sin²(πθ))).          (2)

Use the second estimate only for θ ≠ 0. For r = 1 we have equality
|U(jP)| = D_T(β). We use sin(πu) ≥ 2u on [0,1/2] and ≥ 3.14u on
[0,.001].

## 2. Odd x

Now s is a unit modulo m and s ≡ 1 modulo 8. By the median estimate
some |U(jP)| ≥ .0175 since .367+7.508·.0175 < .5. First
θ ≤ 8^(3/4)/(2T√.0175) < .001, then
mθ ≤ 26.7·8^(3/4)/(3.14√.0175) < 310. Write j/8 = p/r in lowest
terms. Then θ = ‖pX/m + [j ≠ 8]/2‖. Thus we have one of

* I. qX = 4PA + τ, with q,A odd and coprime, 1 ≤ q ≤ 15,
* II. X = mA + τ.

In both cases τ is odd with 0 < |τ| ≤ 310. In I divide out the odd
common divisor. Call j active in I if q | j and j ≠ 8, in II if j = 8.
At inactive j in I we have θ ≥ (.5−15·310/m)/q > .03 by coprimality
and parity, and in II θ ≥ .5−15·310/m. Hence each inactive |U| < 10⁻⁸
by (2). We allow .000001 in all for these terms and the non-nearest
Gauss terms below.

### 2.1. Changing square weights

Use vₚ = w(p−p₀) f(ℓₚ/m), for f(t) = sin²(πt) or sin(πt).
Here are details of the estimates from B8 §1.1 at the new lower limit.
Write c(u) = ∫₀¹ f(t)e(−ut)dt. In order the absolute values are

    |sin(πu)|/(2π|u(1−u²)|),      2|cos(πu)|/(π|1−4u²|).

Use removable limits. On 0 ≤ t ≤ 1/2 the sums Σ_i |c(i−t)| are

    sin(πt)(4−t+t²)/(2πt(1−t²)(2−t)) ≤ 1.16,
    4cos(πt)/(π(1−4t²)) ≤ 4/π.

Indeed keep i = 0,1 in the first and i = 0 in the second and telescope
using 2/(u³−u) = 1/(u−1)−2/u+1/(u+1) and
2/(4u²−1) = 1/(2u−1)−1/(2u+1). For the first bound use
sin(πt)/(πt) ≤ 1−1.43t² by Taylor through degree five, 4−t+t² ≤ 4
and 2(1−1.43t²) ≤ 1.16(1−t²)(2−t). The difference is
.32−1.16t+.54t²+1.16t³, positive using t³ ≥ .48t−.128.
For the second bound use sin(πt/2) ≥ √2 t by concavity.

For Σ_i |c((m/b)(i−t))| we can again reduce t to [0,1/2].
On |i| ≤ 60 integration bounds the total change by π·121·60.5/b.
For |i| ≥ 61 each scaled coefficient is ≤ .16/(|i|−1)² using
|u| ≥ (m/b)(|i|−1) and m/b ≥ 15120000/15120001. Thus the scaled
sums are at most D = 1.17 and 1.282 respectively, allowing
.32(60⁻²+1/60) for the scaled tails.

Expansion of the continuous periodic extension of f(t)e(ht/b),
whose Fourier coefficients are summable, gives E8 (6),

    |V(h)| ≤ Σ_i |c(i−h/b)| D_T((h−i)s/m).                         (3)

For P ∤ h, |U(h)| ≤ (√m/T)γ(h) with γ equal to 1 on odd h and
1/√2 on even h by the denominator bound. Extend the nonnegative
majorant to all h. Write h−i = r₀+km, 0 ≤ r₀ < m, d = i−k.
Then h = r₀+d+kb and i−h/b = (m/b)(d−r₀/m).
Summing W(h/b)γ(h) over k gives (1+1/√2)/2 < .854 since b is odd
and W(t)+W(2−t) = 1/2 on [0,2]. Summing over d costs D and
Σ_{r₀} D_T(r₀s/m) = m/T by orthogonality. Including edges, the
cost for P ∤ h is at most .854D·26.7²/3888+8/b³ since √m > 3888.
This gives **.184** and **.201**, respectively.

### 2.2. Case I

For active j, r = 8/gcd(8,j). In XII5 Lemma 7 the r Gauss terms
have multiplier modulus 1/√r and D_T arguments spaced by 1/r.
The nearest has distance j|τ|/(8qm) since (j/gcd(8,j))/q and A
are odd, cancelling the half shift. All others have distance ≥ 1/(2r),
costing ≤ 448/T² together before the multiplier. Write t = |τ| and

    C(q,t) = Σ_active wⱼ cᵣ min(1,(68.1q/(jt))²),
    (c₂,c₄,c₈) = (.708,.501,.354).

Indeed the nearest distance is < .001 and 8m/(3.14T) < 68.1.
Thus C(q,t) bounds the nearest terms using |V| ≤ 1. By (1)
with the median probability, C(q,t) ≥ .132 is necessary.
Here is the full envelope for odd t. Evaluate C at each lower
endpoint and exclude larger t by testing two above the last upper
endpoint, using monotonicity. For q = 11,13,15 test t = 1.

| q | t | C at most | J₀ | V₁ |
|---|---|---|---|---|
| 1 | 1–65 | 3.130 | 6 | 99 |
| 1 | 67–143 | .594 | 4 | 80 |
| 3 | 1–101 | .909 | 4 | 51 |
| 3 | 103–125 | .198 | 4 | 45 |
| 5 | 1–107 | .429 | 4 | 35 |
| 7 | 1–87 | .228 | 4 | 29 |
| 9 | 1–67 | .134 | 4 | 24 |

For active j, |i| ≤ J₀ implies |(i−jP)s|ₘ > V₁. Otherwise the
centred residue ν satisfies q²ν³ ≡ i³τ² modulo P since s³ ≡ X².
Each row gives q²V₁³+J₀³t² < 1,890,000, so equality holds over ℤ.
If i = 0 we have ν = 0. Otherwise ν and i have the same 2-adic order.
Remove their common power of two and use that odd squares are 1
and odd cubes equal their bases modulo 8. Thus ν ≡ i modulo 8.
But s ≡ 1 mod 8 forces ν ≡ i−jP mod 8, a contradiction.

If |s|ₘ < 100 retain the median probability. As in E8 §4.2, |V| is
a product of two normalised absolute sums. Each selects the largest
or smallest ⌈T/2⌉ residues from T consecutive terms of step s modulo m.
With centred step s₀ there are at most six runs without a wrap since
100T/m < 4. On each run the selection is an interval. For active j
the frequency jPs₀/b is within 15·100/(8b) < .005 of js₀/8, so has
distance ≥ .12 from ℤ. Each interval costs ≤ 1/(2·.12) before
normalisation. One factor already gives |V(jP)| < .001, impossible
by (1).

Otherwise take sin². We have V(0) ≥ (1−D_T(s/m))/2 > .49.
In (3) bound D_T at centred distances ≥ V₁/m by (8.52/V₁)²
by monotonicity of sine up to π/2 and m/(3.14T) < 8.52.
For |i| > J₀ use |c(u)| ≤ .18/|u|³ at |u| ≥ 3 with
|i−jP/b| ≥ |i|−2. Thus each active |V(jP)| is at most

    H = 1.17(8.52/V₁)² + .36((J₀−1)⁻³ + 1/(2(J₀−1)²)).

In each row .184 + C H + .000002 < .245, contradicting (1).

### 2.3. Case II

For |τ| ≥ 17 use the median estimate
.367+.501(26.7/(3.14·17))²+.000001 < .5. Otherwise |τ| ≤ 15.
If 1 ≤ |i| ≤ 34 and ν ≡ is modulo m with |ν| ≤ 180, we have
ν³ ≡ i³τ² modulo m, and 180³+34³·15² < m forces equality.
Thus |τ| is a cube by prime valuations, hence 1 by oddness. Then
ν = i, giving s ≡ 1 modulo P and modulo 8, so x ≡ X ≡ τ modulo m.

The exceptions 1,m−1 are excluded exactly as in E8 §4.3. For x = 1,
Z(−3) = y₅ = 6 and Z(2) = y₂ = 1 on the respective ends. For x = m−1
we have Z(3) = Z(4) = 3 on the high end. On the low end yₚ = p+3.
Take the first positive j with f(j) = C(−j−1)+3j+6 ≥ .95m.
Then j ≤ ⌈2√m⌉ and f(j) < .96m since ⌈2√m⌉+4 < .01m.
Substitution gives Z(−j−1) = ⌊(1+1/m)(m−f(j)+(4+j)/m−1/m²)⌋
between .039m and .051m. This gives p = Z(−j−1)−3 in range
since .051m < .5994P−6.

For the other digits use sin. Expand V(0) with coefficients c(i).
For V(m) = V(−1) drop a constant phase and replace e(ℓₚ/b) by
e(ℓₚ/m) at cost ≤ 2π/b, giving coefficients c(i−1). The i = 0
terms have moduli 2/π and 2/(3π). The terms with 1 ≤ |i| ≤ 34
cost ≤ 1.282(26.7/(3.14·180))² < .003 for either sum.
To sharpen the tails use **distinct residues** for 35 ≤ |i| < m/2.
Both coefficients are bounded by .16/34² there, and the sum of
D_T(is/m) is ≤ m/T since s is a unit. The full tail costs at most

    .16·26.7/34² + .32((m/2−1)⁻²+1/(m/2−1)) < .004,

using the integral bound beyond that range. Consequently V(0) > .629
and |V(m)| < .220. This contradicts (1) since
.201+.501·.220+.000001 < .629/2.

## 3. Even x and the complete list

Write x = 2y, Y = y³, so r = 1 and |U(jP)| = D_T(jY/(8P)).
By the median estimate some D_T ≥ .049 since .130+7.508·.049 < .5.
First the distance z to ℤ is ≤ 1/(2T√.049) < .001 and then
8Pz ≤ 8/(.29968·3.14√.049) < 40. Divide out the common divisor to get

    QY = 8PA+t,    gcd(Q,A) = 1,    1 ≤ Q ≤ 15,    0 < |t| ≤ 40.    (4)

Indeed P ∤ jY, and gcd(Q,t) = gcd(Q,8). For Q ∤ j the distance is
≥ (1−15·40/(8P))/Q > .06, so |U| < 10⁻⁸. At j = iQ we have
D_T(it/(8P)) ≤ min(1,(8.52/(i|t|))²). This gives

* |t| ≤ 17 by .130+1.65(8.52/18)²+.000001 < .5 and
  Σ_{i=1}^{15} i⁻² < 1.65.
* Q ≤ 9 by .130+w₁₀+.000001 < .5 since there is only one multiple
  for Q ≥ 10.

### 3.1. Eliminating odd Q by reflection

Choose S with t(S−1)+2A = Pv for an integer v. This is one progression
of step P. Inside the doubled cube interval with each endpoint inset
by 162 there is such an S since 2(E−7)−324 > P. Let e = 1 for S odd,
2 otherwise. The pairs of indices (S±Qj)/2 for j = e,e+16 are
integral and in the cube interval since Qj ≤ 162.

Apply the criterion in [Wall.lean](../two-pair/Wall.lean) (C12.52)
as specialised in `O8.lean`, theorem `reflect`. For clarity, the inputs
are D = 1, N = m, QX = m(8A)+8t and 8t(S−1)+2(8A) = mv.
If S is odd then v is even since P is odd, giving the required parity.
With n = 8 and p = e+8 the half term is even. The remaining separation
test modulo 2m³ asks for the distance of 64m²pQt from zero to be
at least 16m(m+1)p|t|. Indeed 64pQ|t| ≤ 64·10·9·17 < m
and 64mQ ≥ 16(m+1). Hence at least one of the two pairs has equal
cube digits, a contradiction.

### 3.2. Even Q

Now t is even. For |t| = 16 the first active D_T is below .265
because sin(2πT/P) < .96 on .29968 < T/P < .3 and
(.96/(2·3.14·.29968))² < .265. By monotonicity of the weights
the largest upper bound comes at Q = 2, giving

    .130+.988·.265+Σ_{i=2}^7 w_{2i}(8.52/(16i))²+.000001 < .5.

If Q = 8 then |t| = 8. For the single active term use
sin(π/P) ≥ 3.1415/P and that sin(πu)/u decreases on (0,1).
Thus D_T(1/P) ≤ (sin(.29968π)/(.29968·3.1415))² < .859²
and .130+.501·.859²+.000001 < .5.

This leaves Q = 2,4,6. Use (4) modulo 8, since y³ is odd or divisible
by 8, and gcd(Q,t) = gcd(Q,8). At Q = 2, |t| = 2,6 we have y odd
and X = 8Y ≡ 4t modulo 4m so x is in 𝒦₈. The remaining rows are

| Q | Magnitudes for odd y | Magnitudes for even y |
|---|---|---|
| 2 | 10,14 | 8 |
| 4 | 4,12 | 8 |
| 6 | 2,10,14 | 8 |

Both signs of every displayed magnitude are included.

## 4. The two digits with s = 4 outside 𝒦₈

Here y is odd and y ≡ ±1 modulo P. The options 1,4P−1 lie over
digits in 𝒦₈. Thus y = 2P+ε, x = 4P+2ε with ε = ±1. These occur in
(4) with Q = 4, t = 4ε and A = a = 4P²+6Pε+3 odd. No other row
gives this residue by reduction modulo P. We shorten E8 §3.4's sweep.

Set N = 2P. We have B = 2P+2ε divisible by 4. Write

    uₚ = [c+p]_N,     yₚ = 4uₚ+ρ+[uₚ ≥ σ].

Then (c,ρ,σ) is (−B/4,3,1) on the low end and (B/4−1,0,N−1)
on the high end. Take η = −1 or 1 respectively. For k₀ = ηj with
j = 3 or 4, and an integer C₀, put

    d₀ = Yk₀/P + Y/(8P²) − ρ − 1 + σ/N − 4C₀.

We have Y/(8P²) = P+3ε/2+3/(4P)+ε/(8P²), so
Y/(8P²)−ρ−1+σ/N differs from ε/2 plus an even integer by at most
2/P. Since Y/P = 2a+ε/P with a odd, we can choose j then C₀ so
|d₀−ε/2| ≤ 6/P. Take n = ηi for 0 ≤ i ≤ ⌊.4√P⌋ and set

    k = k₀+4n,    dₙ = d₀+4εn/P,    H(n) = 2Y C(k)+2an+C₀.

Then k stays in the cube window and |dₙ−ε/2| ≤ (6+1.6√P)/P < .002.
By substitution F(k) = 4H(n)+ρ+1−σ/N+dₙ.

Use p/P in [.56,.58] for (low, ε = 1) or (high, ε = −1), and
[.10,.14] otherwise. These intervals fit the square window.
Modulo one, uₚ/N is within 3/P of .75+p/(2P) on the low end and
.25+p/(2P) on the high end. Thus 2 ≤ uₚ ≤ N−3 and [uₚ−σ]_N/N is in
[.02,.4] for ε = 1 or [.52,.9] for ε = −1. If [H(n)]_N = uₚ,
then Z(k) = yₚ. Indeed put B′ = ρ+1−σ/N+dₙ, so 0 ≤ 4uₚ+B′ < m.
The digit is the floor of

    4uₚ+ρ+1 + (uₚ−σ)/N + dₙ + B′/m.

After using the nonnegative residue of uₚ−σ, the last three terms
sum to a number strictly between 0 and 1. Returning to the signed
difference subtracts one exactly for uₚ < σ.

Since Y ≡ ε modulo N and a ≡ 3 modulo P, εH(ηi) is congruent modulo N to

    R(i) = 2C(η(j+4i))+6εηi+εC₀.

Successive differences 8(j+4i)+16−4η+6εη lie between 32i+24 and
32i+58. Thus R sweeps more than 2P since 16(.4−1/1374)² > 2, with
steps below .010P. The target εuₚ consists of at least .02P−1
consecutive residues modulo N. Take the first lift of its starting
point at or above R(0), then the first R(i) at or above that lift.
The step bound prevents skipping the target. This proves the collision.

## 5. Finite part for all other even digits

The finite assertion is that every instance of (4) in the ten rows
of §3.2 with s ≠ 4 has a square/cube equality in §1's windows on
**each** end. The verification program is `verify.cpp`. The proof
uses its witness checks and complete enumeration only. See NOTES.md
for the distinction between the full witness pass and the aggregate
checks after the pass.

### 5.1. Enumeration

Sieve up to 199,999,999 by marking from p² at every unmarked p up
to the square root. The disjoint blocks of a million intersected with
[1,890,000,200,000,000) visit every required prime. For each row
(Q,t₀) with t₀ positive, `certified_roots` checks all roots of
Qr³ = t₀ modulo P. When P ≡ 2 mod 3 cubing is bijective by Fermat.
Otherwise either three distinct roots are verified directly (degree
three), or (t₀/Q)^((P−1)/3) ≠ 1 modulo P certifies absence by Fermat.
The extraction routine is dispensable for the soundness argument.

For each root take r and P−r with the corresponding signed t. For
each sign every lift y in (0,4P) is its representative plus jP,
j = 0,1,2,3. Test divisibility by 8P in (4), then coprimality of
the quotient with Q. At s = 4 assert the exact digit and row from
§4. Every other survivor goes through both calls to `check`.

The following count check was useful for detecting a faulty assumption
about signs. Count both signs together for each positive root.

* t₀ = 8 gives two even y per sign. The quotient A is odd since
  Qy³ is divisible by 16. At Q = 6 it is prime to 3 since 3 ∤ t₀.
  Total multiplicity four.
* Q = 4 and t₀ = 4,12 give two odd y per sign, differing by 2P.
  Their quotients differ by an odd integer since
  ((y+2P)³−y³)/(2P) is odd. Total multiplicity two.
* At Q = 2,6 and t₀ ≡ 2 modulo 4, the condition modulo 8 fixes one
  odd y modulo 4 per sign. The candidates y,4P−y on opposite signs
  have quotients summing to (Q/2)(y²−y(4P−y)+(4P−y)²), odd. Again
  3 ∤ A at Q = 6. Exactly **one across the signs** survives.

### 5.2. Collision certificate

The finder looks in classes k = r+Qn. Modulo g = gcd(x²,m) the phase
F(k) is Xr/m+X/m²+8tn/m by (4), since g divides 8 and X.
We approximate the square rounding cut in this progression and try
two spacings, updating by finite differences. We invert s/g modulo
m/g to propose p. These are search choices. Failure to find a hit
aborts the run.

For each proposed (p,k), `check` tests the window endpoints, recomputes
yₚ from §1, and calculates

    a ≡ X C(k) mod m,     d ≡ Xk mod m²,
    z = [a m² + d m + X]_{m³},     yₚ = ⌊(m+1)z/m³⌋.

The last equality is asserted. Indeed z/m³ = {F(k)/m}, even for
negative k. The residues a,d can be signed since the last remainder
is Euclidean. Theorems `cube` and `reject` in `O8.lean` prove this
integer check sufficient to contradict disjointness. The link from
disjointness to the end lengths is the written argument of §1.

For size bounds m < 1.6·10⁹, |k| < 2·10⁸ even with the trial spacings,
and 2m² < 5.12·10¹⁸. The Euclidean algorithm uses coefficients of
magnitude at most m/g (including its last update). The inverse times
the reduced square difference fits in signed 64 bits. The largest
root check Q(r² mod P)r is below 6P². Products involving X use signed
128 bits, with X(1+rm) < 3.3·10³⁷ for 0 ≤ r < Q ≤ 6 and
(m+1)m³ < 6.6·10³⁶. The phase products reduce the factors before
multiplication. The build also checks undefined behaviour at runtime.

Together the analytic exclusions, the special sweep and this finite
assertion contradict reaching E. Since the ends are integers, being
below E is equivalent to being below .5994P.
