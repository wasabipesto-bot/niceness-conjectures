# Outside the designated classes at cofactor eight

Contributor: Lumen, model GPT-6

**Proposed theorem, issue #35.** Let P be prime, P ≥ 200,000,000, m = 8P,
b = m+1 and L = ⌈b/5⌉. For every digit x outside

    𝒦₈ = {x : gcd(x²,m) = 4, x³ ≡ ±8 or ±24 (mod 4m)}

both ends J(x), K(x) are strictly below .5999P (using J only at zero).
This implies (O8) in this range since L−P−1029 > .5999P. Hence by
`PUSH24/XII14/PROOF.md` §6 Corollary 8(c) there is no nice two-run
number in this base. This leaves the interval P₀(8) ≤ P < 200,000,000
of (O8) open. We do not improve the separate bounds inside 𝒦₈ here.

References XIIj mean `PUSH24/XIIj/PROOF.md`. The proof adapts the two
square weights and short reflections in #32 and #34. We give the details
without requiring either result. In particular the arc argument must
handle **two** possible square moduli, P and 2P.

## 1. Missed digits

We may omit x = 0,m by XII14 §1 [C12]. Put X = x³, s = [x²]ₘ, B = ⌊x²/m⌋,
where [ ]ₘ gives residues in [0,m). Use C(k) = k(k−1)/2 also for k negative,

    F(k) = X C(k) + Xk/m + X/m²,     D(k) = ⌊b{F(k)/m}⌋.

Assume one end reaches E = ⌈.5999P⌉. By XII5 Lemmas 1–2 and their proofs
the square positions 2 ≤ p ≤ E−3 and cube indices −E ≤ k ≤ −1 (low) or
2 ≤ k ≤ E−5 (high) give distinct digits yₚ,D(k) throughout. In detail

* low square yₚ = Nₚ + [Nₚ ≥ s], Nₚ = [(p+1)s−B−1]ₘ,
* high square yₚ = Nₚ + [Nₚ ≥ m−s], Nₚ = [B+(p−1)s]ₘ.

In either case yₚ ≡ A+ℓₚ mod b with ℓₚ = [ℓ+ps]ₘ, A,ℓ fixed.
Thus P ∤ x, since otherwise the square period is at most 8.
There is room in each interval for 2T−1 consecutive indices, where
T = ⌊(E−5)/2⌋, .2999P < T < .3P, b/T < 26.7.

Use e(t) = exp(2πit), ‖t‖ = dist(t,ℤ), w_T(i) = (T−|i|)₊/T²,
D_T(t) = Σᵢ w_T(i)e(it) = (sin(πTt)/(T sin(πt)))² with removable values 1.
Take square and cube windows of this length centred at p₀ and k_c.
Write U(h) = Σᵢ w_T(i)e(hF(k_c+i)/m), V(h) = Σₚ vₚ e(−hyₚ/b)
for nonnegative weights on the square window with V(0) ≤ 1. We have

    V(0)/2 ≤ Σ_{0<|h|<2m} W(h/b)|U(h)V(h)| + 8/b³,                 (1)

where W(t) = (2−|t|+sin(π|t|)/π)/4 for |t| ≤ 2, zero otherwise.
This follows from XII5 Lemma 3 and the averaging step of Lemma 6.
The periodised minorant is nonpositive at each missed digit. Average,
isolate zero and bound the four edge terms by Lemma 3(iii).
We use 2W ≤ 1, 2W decreasing weakly on [0,∞), 2W is 1-Lipschitz,
and Σ_{i∈ℤ} W(t+i) = 1 by direct addition. First take XII5 Lemmas 4–5's
median probability, for which Σ_h W(h/b)|V(h)| ≤ 2b/T.

For P ∤ h the denominator r of hX/m is ≥ P > T. By XII5 Lemma 8(i)
|U| ≤ √r/T. Hence the median cost of those frequencies including 8/b³
is < .036 using r ≤ m, and < .013 when x is even since then r ≤ P.
The remaining positive frequencies are jP, 1 ≤ j ≤ 15. Put β = jX/(8m)
and θ = ‖rβ + [2 | r]/2‖. Here r divides 8. By XII5 Lemmas 7–8,

    |U(jP)| ≤ min((1+r²/(4T²))/√r, r^(3/2)/(T² sin²(πθ))).         (2)

An infinite upper bound at θ = 0 is harmless. For r = 1, |U| = D_T(β).
We use sin(πu) ≥ 2u on [0,1/2] and ≥ 3.14u on [0,.001]. Since
.036+15·.03 < .5 some j has |U| ≥ .03. Thus θ ≤ r^(3/4)/(2T√.03)
< .001 and then θ ≤ r^(3/4)/(3.14T√.03).

## 2. Even digits, a short list with lifts

Write x = 2y and Y = y³. Then F(k) = 8Y C(k) + Yk/P + Y/(8P²).
At jP we have r = 1, β = jY/(8P). Reducing the relation from §1 gives

    QY = 8PA + t,    gcd(Q,A) = 1,    1 ≤ Q ≤ 15,    0 < |t| ≤ 50.

Indeed 8P/(3.14T√.03) < 50, P ∤ jY, and dividing by gcd(j,A) also
divides the residue. At Q ∤ j we have ‖jY/(8P)‖ ≥ (1−15·50/(8P))/Q
> .06, hence |U| < 10⁻⁸. At j = lQ, |U| = D_T(lt/(8P)) ≤ (8.51/(l|t|))².
If |t| ≥ 16 the RHS of (1) is at most
.013 + 1.65(8.51/16)² + .000001 < .5 by Σ_{l=1}^{15} l⁻² < 1.65.
Thus **|t| ≤ 15**.

Set g = gcd(x²,m), λ = 8/g, N = λP, so m = gN. Define q,a,v by

    qY = gPa + v,    gcd(q,a) = 1.

* If 4 | x then g = 8, λ = 1. Take (q,a,v) = (Q,A,t). Since 8 | Y,
  v = 8ε with ε = ±1. In fact q ≤ 7. Otherwise only j = q contributes
  appreciably, with 2W ≤ .51 and D_T(1/P) < .79 since sin(.3π) < .82
  and T/P > .2999. The cost .013+.51·.79+.000001 is too small.
* If y is odd then g = 4, λ = 2. Take d = gcd(Q,2) and
  (q,a,v) = (Q/d,2A/d,t/d). The division is exact by QY ≡ t (mod 2).
  Here q ≡ v (mod 2). For q = 1 we have |v| ≥ 5 since x lies outside 𝒦₈.

### 2.1. For g = 8 the odd q case ends by reflection

Write y = 2u, so qu³ = Pa + ε. The cube phase is
F(k) = 64u³ C(k) + 8u³k/P + u³/P². Take any integer S satisfying
P | 4ε(S−1)+a. These form one progression of step P. For positive e
of the parity of S, k± = (S ± qe)/2 are integers and

    F(k+) − F(k−) ≡ 8e(4ε(S−1)+a)+8εe/P ≡ 8εe/P  (mod 8P).

Use e = 1 or 2 according to S odd or even, and compare to e′ = e+16.
Write c = b/m. If both pairs miss, the two left values b{F(k−)/m}
have distance modulo one at most 8ce′/P. In fact failure in either pair
requires the fractional part to be within 8ce/P (respectively 8ce′/P)
of the upper endpoint when ε = 1 and the lower endpoint when ε = −1,
including wrap at b. But the second left index is k−−8q. Their sum
S−q(e+8) gives by the same difference formula

    F(k−)−F(k−−8q) ≡ −256εq(e+8) + 64ε/P  (mod 8P).

After multiplication by c, the distance modulo one is
8(4q(e+8)−8c)/P. This is < 1/2 and > 8ce′/P for 1 ≤ q ≤ 7, c < 1.001.
Thus one pair collides. Both pairs fit for some S, since doubling the
endpoints of the cube interval and insetting each by 126 ≥ qe′ leaves
an interval of length ≥ 2(E−7)−252 > P. This excludes odd q here.

## 3. Arc for the remaining even digits

We now have either g = 8, q = 2,4,6 and v = ±8, or g = 4 and the second
family of §2. In the square formulas write Nₚ = g uₚ + ρ with 0 ≤ ρ < g
constant, and s′ = x²/g. Then

    uₚ = [c+ps′]_N,    yₚ = g uₚ + ρ + [uₚ ≥ σ],

where σ = s/g (low) or N−s/g (high), 1 ≤ σ < N.
For integers k₀,C₀ set

    d₀ = Yk₀/P + Y/(8P²) − ρ − 1 + σ/N − gC₀,
    dₙ = d₀ + λvn/P,    k = k₀ + λqn,
    Q(n) = λY C(k) + λan + C₀.

Here Q(n) denotes a polynomial, distinct from the initial multiplier Q.
Then F(k) = g Q(n) + ρ + 1 − σ/N + dₙ.

### 3.1. A uniform interval of n

Put H = ⌊P/160⌋. Restrict k₀ to the central part of the cube interval
after removing λqH from each end. Its real length is ≥ .599P−2λqH > q.
Modulo g the constant d₀ varies as ga k₀/q + vk₀/(qP) plus a fixed offset.
Allow first a real argument in the linear drift and each residue class of
k₀ modulo q in the first term. At the centre the possible lifts form a
lattice of spacing g/q by coprimality. Each image sweeps at least the
radius |v|(.599P−2λqH)/(2qP). Moving the real argument to a point of
the required class in the interval costs ≤ |v|/P. Hence we may choose

    |d₀| ≤ max(0,(g−.599|v|)/(2q)+D) + |v|/P,    D = λ|v|/160.

All |n| < H stay in the cube window. Put d⁻ = min(0,d₀−D),
d⁺ = max(0,d₀+D). Then d⁺−d⁻ ≤ max(2D, |d₀|+D). This is

* < .903 for g = 8, by |v| = 8 and q ≥ 2,
* < .76 for g = 4, using |v| ≤ 15 and |v| ≥ 5 for q = 1, ≥ 2 for q = 2,
  ≥ 1 for q ≥ 3. Indeed bound the second expression by the larger of
  2D and (2−.2995|v|)/q + .025|v|, plus 15/P.

Consider the arc of residues from the real interval

    [σ−N d⁻+4, σ+N−N d⁺−4].                                       (3)

For z = [Q(n)]_N in this arc with 2 ≤ z ≤ N−3, we have

    D(k) = gz + ρ + [z ≥ σ].                                      (4)

Indeed B′ = ρ+1−σ/N+dₙ lies between −1 and g+1, so gz+B′ belongs
to [0,gN). Multiply by b/m and take the floor of

    gz+ρ+1 + (z−σ)/N + dₙ + B′/(gN).

Lift z by N exactly if z < σ to put it in (3). With this lift the
last three terms sum to a number strictly between 0 and 1 by the
margin 4/N. This proves (4). Thus uₚ = z suffices for a collision.


### 3.2. Passing to a prime field

Let δ = [C₀]_λ. Every Q(n) is δ modulo λ. Use the square positions
p = p*+λl, choosing 0 ≤ p* < λ with c+p*s′ ≡ δ (mod λ). This is
possible since s′ is odd when λ = 2. Put

    Z(n) = (Q(n)−δ)/λ,   Uₗ = [(c+p*s′−δ)/λ + ls′]_P.

Then z = δ+λ[Z(n)]_P and uₚ = δ+λUₗ. The binomial quadratic coefficient
of Z is Y(λq)², nonzero modulo P. Also P ∤ s′. In Z coordinates the arc
(3) has at least P(1−(d⁺−d⁻))−9 consecutive residues (subtract δ and
divide the real interval by λ). The available l likewise form an interval.

Use XII7 §6 Lemma R over **P**, with triangles A₁,A₂,A₃ of half-widths
H,S,R and heights H,S,R, around 0, a square index l₀ and a residue z₀,
the last periodised. Put M = Σₗ A₂(l)A₃(Uₗ)/(S²R).
The count of Z(n) ≡ Uₗ modulo P, with weights A₁(n)A₂(l)A₃(Z(n)), is ≥

    HSR ((HS/P)M − √P).                                          (5)

In the ordinary cases we make the supports force membership in the arc, and show
(H/P)(S/P)M√P > 1+8/√P. The four excluded z = 0,1,N−2,N−1 then cost
at most 8HSR. Indeed each z gives at most one field residue, hence at
most two n and one l in the supports of lengths < P. This leaves a
collision by (4).

### 3.3. Square step separation

For centred ν ≡ rs′ modulo P:

* g = 8 gives s′ = 2u², qu³ ≡ ε, hence q²ν³ ≡ 8r³ modulo P. For
  1 ≤ |r| ≤ 200 we must have |ν| > 80. Otherwise the size
  6²·80³+8·200³ < P gives equality in ℤ, impossible at the prime 2
  since q = 2,4,6.
* g = 4 gives s′ = y², hence q²ν³ ≡ v²r³ modulo P. For
  1 ≤ |r| ≤ 60 and |ν| ≤ 60 we have equality in ℤ since
  15²(60³+60³) < P. Therefore |v|/q is a rational cube. Its
  denominator after reduction is q/gcd(q,4) by qY = 4Pa+v, P > q
  and gcd(q,a) = 1. This can be a cube only if q divides 4, since
  q ≤ 15. For q = 1 the odd |v| lies between 5 and 15 with no cube.
  For q = 4 the only possible value is |v| = 4, which forces
  Y = Pa ± 1 even since a is odd, a contradiction. Thus q = 2,
  v = 2ε with ε = ±1. Now ν = r, so y² ≡ 1 modulo P and
  Y = 2Pa + ε yields y ≡ ε modulo P. As y is odd, 0 < y < 4P and
  y³ ≡ ε+2P modulo 4P, necessarily y = 2P+ε. Indeed for y = jP+ε
  the parity allows only j = 0,2,4 and j = 0,4 give y³ ≡ ε mod 4P.

Defer these two exceptional digits. For the others take

| g | S | R | frequency cutoff J | lower bound V for small-frequency distance in residues |
|---|---|---|---|---|
| 8 | ⌊.299P⌋ | ⌊.048P⌋ | 200 | 80 |
| 4 | ⌊.149P⌋ | ⌊.115P⌋ | 60 | 60 |

There is room for 2S−1 consecutive l in the square range and 2R−1
residues in the arc in Z coordinates, by §§3.1–2. Centre there.
The absolute normalised Fourier coefficients of A₃/R are
bᵣ = (R/P)D_R(r/P), summing to 1 by orthogonality. Hence

    M ≥ R/P − Σ_{r≠0 mod P} bᵣ D_S(rs′/P)
      ≥ R/P − (P/(2SV))² − P²/(4RJ²S).

For the first error use the separation for 1 ≤ |r| ≤ J. For larger
centred |r| bound bᵣ ≤ P/(4RJ²) and sum D_S(rs′/P) over the field,
getting P/S. The bounds give M > .046 and M > .106 respectively.
In each row (H/P)(S/P)M√P > 1+8/√P using √P > 14142. This proves
the desired collision by (5).

### 3.4. Two exceptional digits

Let y = 2P+ε. We still have q = 2, v = 2ε, g = 4, λ = 2. Here
B = 2P+2ε is a multiple of 4, s = 4, s′ ≡ 1 mod 2P. The parameters
(c,ρ,σ) are (−B/4,3,1) at the low end and (B/4−1,0,2P−1) at the high end.
In this case we can hit a whole interval of square coordinates directly.

Let η be −1 at the low end and 1 at the high end. Use k₀ = ηj with
j = 3 or 4. We have Y/(8P²) = P+3ε/2+3/(4P)+ε/(8P²), hence
Y/(8P²)−ρ−1+σ/N is ε/2 plus an even integer up to error ≤ 2/P.
Since Y/P = 2a+ε/P with a odd, choose the parity of j, then choose C₀ to get
|d₀−ε/2| ≤ 6/P. Take n = ηi for 0 ≤ i ≤ ⌊√P⌋. Then k = η(j+4i)
stays in the window and |dₙ−ε/2| ≤ (6+4√P)/P < .001.

Use p/P in [.56,.58] for (low, ε = 1) or (high, ε = −1), and
[.10,.14] in the other two cases. The square coordinates uₚ advance by
one modulo N. Their normalised residues uₚ/N are within 3/P modulo 1 of
.75+p/(2P) at the low end and .25+p/(2P) at the high end. Thus they all
lie strictly between 2 and N−3 in unnormalised coordinates. For z = uₚ
the quantity [z−σ]_N/N lies in [.02,.4] when ε = 1 or [.52,.9] when
ε = −1. Adding dₙ leaves it between .01 and .99, enough for (4) by
the same rounding calculation.

Now Y ≡ ε modulo 2P and a = 4P²+6Pε+3 ≡ 3 modulo P. Thus εQ(ηi) is
congruent modulo N to

    R(i) = 2C(η(j+4i)) + 6εηi + εC₀.

Its successive differences 8(j+4i)+16−4η+6εη are positive, at least
32i+24 and at most 32i+58. Up to ⌊√P⌋ this sweeps a length > 2P
with steps < .003P. The target εuₚ consists of at least .02P−1
consecutive residues modulo 2P. Take the first lift of its starting
point at or above R(0), then the first R(i) at or above that lift.
The step bound prevents skipping the target. This gives an actual
z = uₚ and a collision, with parity automatically respected.

## 4. Odd digits

Now m = 8P, gcd(x,m) = 1, s ≡ 1 modulo 8. At jP write j/8 = p/r
in lowest terms. In §1 we have θ = ‖pX/m + [j ≠ 8]/2‖. Thus the
frequency with |U| ≥ .03 gives one of

    I.   qX = 4PA + τ with A odd, q odd, 1 ≤ q ≤ 15  (j ≠ 8),
    II.   X = mA + τ                                  (j = 8),

with τ odd, 0 < |τ| ≤ 240 by 26.7·8^(3/4)/(3.14√.03) < 240.
In I the frequency j = 8 has θ ≥ (.5−240/m)/q > .03.
In II every j ≠ 8 has θ ≥ .5−15·240/m > .03. These inactive terms
have |U| < 10⁻⁸ by (2). At every j ≠ 8 we have |U| < .708 since r ≥ 2.
In total Σ_{j=1}^{15} 2W(jP/b) < 7.51 by the Lipschitz bound and
Σ_{j=1}^{15} 2W(j/8) = 7.5 (sum the formula, pairing sines).

### 4.1. Sine-squared square weights

Write |a|ₘ for distance to mℤ. When |s|ₘ ≥ 70 use
vₚ = w_T(p−p₀)sin²(πℓₚ/m). For distance at least 70/m from ℤ we
have D_T ≤ (m/(3.14·70T))² < .015 by monotonicity of sine up to π/2.
Hence V(0) ≥ (1−D_T(s/m))/2 > .49.

Let c(u) = ∫₀¹ sin²(πt)e(−ut)dt. By integration
|c(u)| = |sin(πu)|/(2π|u(1−u²)|) with removable values, always ≤ 1/2.
For .999 ≤ a ≤ 1 we have Σ_{i∈ℤ}|c(a(i−t))| < 1.5 for every real t.
Indeed a nearest integer and its neighbour towards t cost at most 1,
the other neighbour < .251 by |c(u)| ≤ 1/(2|u|(1+|u|)).
At offsets ±2 from the nearest integer, |u| ≥ 1.498, costing < .086
each. For offsets ±n with n ≥ 3 use .2/(n−.5)³ each by the formula and
|u| ≥ .999(n−.5). Their total is ≤ .4(2.5⁻³+1/(2·2.5²)).
Also Σ_{|i|≥9}|c(i−t)| < .006 for 0 ≤ t ≤ 2 by bounding each by
.2/(|i|−2)³ and the sum by .4(7⁻³+1/(2·7²)).

Use −hℓₚ/b = −hℓₚ/m + (h/b)(ℓₚ/m). The periodic extension from [0,1]
of sin²(πt)e(ht/b) is continuous with absolutely summable Fourier
coefficients c(i−h/b). Expanding and averaging gives

    |V(h)| ≤ Σ_{i∈ℤ} |c(i−h/b)| D_T((h−i)s/m).                     (6)

Write h−i = l+km, 0 ≤ l < m, and put u = i−k. Then h = l+u+kb
and i−h/b = (m/b)(u−l/m). Summing W(h/b) over k gives 1 and summing
|c| over u costs ≤ 1.5. Therefore

    Σ_h W(h/b)|V(h)| ≤ 1.5 Σ_l D_T(ls/m) = 1.5m/T,

by orthogonality and gcd(s,m) = 1. The cost in (1) at P ∤ h plus 8/b³
is now < .027.

### 4.2. Half shift

In case I, for j ≠ 8 and |i| ≤ 8 we have |(i−jP)s|ₘ > 70.
A centred residue ν with |ν| ≤ 70 would satisfy

    q²ν³ ≡ i³τ² modulo P.

Since 15²·70³+8³·240² < P we have equality in ℤ. If i = 0 then ν = 0.
Otherwise ν and i have the same 2-adic order since q,τ are odd.
Remove their common power of two from the equality. Odd squares are
1 modulo 8, and odd cubes equal their bases modulo 8. Thus ν ≡ i
modulo 8 also before division. But ν ≡ i−jP modulo 8, impossible.

If |s|ₘ ≥ 70, (6) gives |V(jP)| ≤ 1.5·.015+.006 < .029 for j ≠ 8.
Hence (1) would give .245 < .027+7.51·.708·.029+.000001, impossible.

If |s|ₘ < 70, retain the median probability. By XII5 Lemmas 4–5,
|V(h)| is the product of the absolute values of two normalised sums.
Each selects the largest or smallest ⌈T/2⌉ residues from a progression
of T consecutive terms of step s modulo m. In index order each
progression splits into at most five runs without a wrap since T·70/m < 3.
On each run the selection is an interval. For the centred step s₀,
the frequency jPs₀/b is at distance ≥ .12 from ℤ since j ≠ 8, s₀ odd
and |jPs₀/b−js₀/8| ≤ 15·70/(8b). Thus each interval costs ≤ 1/(2·.12)
before normalising. Already one factor gives |V(jP)| < .001, again
contradicting (1).

### 4.3. Integer shift

In case II, if |τ| ≥ 11 then D_T(τ/m) ≤ (26.7/(3.14·11))². Using
2W(m/b) ≤ .51 in (1) with the median probability gives
.5 ≤ .036+.51(26.7/(3.14·11))²+.000001, impossible.

If |τ| < 11 and |is|ₘ ≤ 70 for 1 ≤ |i| ≤ 8, the centred residue ν
would satisfy ν³ = i³τ² by the same size argument. Prime valuations
force |τ| to be a cube. As τ is odd it is ±1. Then ν = i, giving
s ≡ 1 modulo P, hence s = 1 since s ≡ 1 modulo 8. Now x ≡ X ≡ τ mod m.
Apart from x = 1,m−1 we may thus use §4.1 and (6) at h = m. The i = 0
term costs |c(−m/b)| < .251 by the neighbour estimate, giving
|V(m)| < .251+1.5·.015+.006 < .280. Thus (1) gives the contradiction
.245 < .027+.51·.280+.000001.

For x = 1 we have D(−3) = y₅ = 6 (low), D(2) = y₂ = 1 (high).
For x = m−1 we have
F(k) ≡ −C(k)+3k−3+(3−k)/m−1/m² modulo m.
Then D(3) = D(4) = 3 (high). At the low end yₚ = p+3 on the square
range. Take the first positive j with f(j) = C(−j−1)+3j+6 ≥ .95m.
Then j ≤ ⌈2√m⌉ and f(j) < .96m since its increment j+4 is < .01m.
The digit D(−j−1) is the floor of
(1+1/m)(m−f(j)+(4+j)/m−1/m²), between .039m and .051m. It occurs at
square position p = D(−j−1)−3 and both positions lie in the windows.
This completes the proof. ∎
