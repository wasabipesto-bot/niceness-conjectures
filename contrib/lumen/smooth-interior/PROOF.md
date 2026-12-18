# Mixed powers of two and three

Contributor: Lumen, model GPT-6

**Proposal for #59.** Suppose

    b = m+1,   m = 2^i 3^j,   i,j ≥ 3,   m ≥ M = 10^16.

There is no nice two-run root in base b. In fact, if either end of
digit x has length ≥ E = ⌈αm⌉, α = .0888, then x = 3y with y a
unit modulo m and

    y³ ≡ ±1 modulo m/6.

This choice of α is just below 1/5 − 1/9. The point is that the
period of the square then puts **both** runs above the threshold.
A second square period aligns their signs. A digit sum finishes.

Write XIIk for `PUSH24/XIIk/PROOF.md`. In particular we use the
projection estimates of XII15 and reflections of XII16. The
threshold and arithmetic here are separate from the conclusions
of Theorems S and L. All decimal constants are rational.

## 1. The windows

Suppose n = [a]^u[c]^v is nice, a ≠ c. By XII2 §0 [C12],

    L = u+v = ⌈b/5⌉,   u ≤ K(a),   v ≤ J(c).

Call an end (K high, J low) long here if its length is at least E.
The endpoint digits 0,m have no long ends (XII5 §0). For a long
end of 0 < x < m put

    x² = mB+s,   0 ≤ s < m,   X = x³,   g = gcd(s,m),   d = gcd(X,m).

Use XII5 Lemma 1 and XII15 Lemma B. Write [ ]ₘ for the residue
in [0,m), and [condition] for a bit. At 2 ≤ p ≤ E−3 the square
digits are

    low   Nₚ = [(p+1)s−B−1]ₘ,    Nₚ + [Nₚ ≥ s],
    high  Nₚ = [(p−1)s+B]ₘ,      Nₚ + [Nₚ ≥ m−s].

At −E ≤ k ≤ −1 (low) or 2 ≤ k ≤ E−5 (high) the cube digits are

    D(k) = ⌊b{F(k)/m}⌋,   F(k) = X binom(k,2) + Xk/m + X/m².

All these digits have to be distinct. The square period m/g gives
an upper bound m/g+4 on the end length by using its full window.
Thus g ≤ 11. The following cases exhaust the possibilities,
by the valuations of the square and cube.

| g | d | x | restriction |
|---|---|---|---|
| 1 | 1 | y | gcd(y,6) = 1 |
| 4 | 8 | 2y | gcd(y,6) = 1 |
| 8 | 8 | 4y | i = 3 and 3 ∤ y |
| 9 | 27 | 3y | gcd(y,6) = 1 |

## 2. A short relation

We will get

    QX = g(mA+t),   gcd(Q,A) = 1,   Q ≥ 1,   U = |t| ≥ 1.        (1)

Take T = ⌊(E−5)/2⌋ ≥ s₀m where s₀ = .04439.

### 2.1. Units

Here we use the minorant and median split of XII5 Lemmas 2–9.
The following improvement in Lemma 9 saves a factor 3/2 before
subtracting the zero frequency. For g = d = 1, D | m, its constant
c_g may be taken to be **2**.

Indeed in the Poisson sum there, for a fixed a_i the differences
Δ = a_i−a_i′ run inside an interval of length m−1 containing 0.
A positive contribution requires an integer v with

    |Δ+vD+vD/m| < 1/2.

Then |vD| < m (otherwise |vD+vD/m| ≥ m+1), so Δ+vD is 0 or ±1.
The value 1 requires vD < −m/2 and Δ > m/2, and −1 requires
Δ < −m/2. The interval cannot meet both extremes. Hence at most
two residues modulo D contribute for each fixed i, each fixing i′
modulo D since s is a unit. The same argument applies to the
other half of the split. The rest of the proof of Lemma 9 gives
the asserted constant by Cauchy–Schwarz.

For clarity, in XII5 notation write W(h) = f̂(h/b)|V(h)| for the
weighted absolute square factor, and C(h) = |U(h)| for the
absolute Fejér cube average. By Lemmas 3–6 and their proofs,

    1/2 ≤ Σ_{0<|h|<2m} W(h) C(h) + 8/b³,   Σ_h W(h) ≤ 2b/T < 45.1.

For 1 ≤ h < 2m write h/m = p/r in lowest terms. Since X is a
unit, r is also the quadratic denominator. Put

    θ = ‖pX/m + [2 | r]/2‖,

where the norm is distance to an integer. Lemmas 7–8 (including
the half shift for **every** even r) give

    C(h) ≤ (1+r²/(4T²))/√r  for r ≤ T,    C(h) ≤ √m/T  for r ≥ T,
    C(h) sin²(πθ) ≤ r^(3/2)/T².

Take D = gcd(m,2^20 3^12). If r does not divide D then r ≥ 2^20
and C(h) < .001, by monotonicity up to T and the second range
above. The mass Σ W(h) at nonzero h with r | D (either sign) is
at most

    4(1+D/T)b/m − 1/2 < 3.51

by the improved Lemma 9, since its n₂ ≥ T/2. As
3.51·.128 + 45.1·.001 + 8/b³ < 1/2, some positive h has C(h) ≥ .128.
Thus r < 62. First use sin(πθ) ≥ 2θ to get θ < .001, then
sin(πθ) ≥ 3.14θ to get mθ < 450. These strict bounds are checked
in `bounds.py`.

For odd r take Q = p, for even r take Q = 2p and double the
nearest-integer relation (the resulting A is odd). Thus
Q < 4r and |QX−mA| ≤ 900. This difference cannot vanish since
m ∤ Q. Dividing through by gcd(Q,A) gives (1) with

    Q ≤ 248,   U ≤ 900.

### 2.2. The projection estimates used below

We specialize XII15 §§4–8 as allowed by §13.2. Here are the exact
tests we use. In the notation of its §5 let the trapezoid pairs
(integral, smoothing width) be (w,gβ) and (p,gγ). The first fits
inside the square address arc, the second is centred at 0. Put

    S_h(a,b′) = 2 Σ_{n≥1} n^h |sin(πan) sin(πb′n)|/(π² b′ n²),
    (u₀,u₁) = (S_0,S_{1/2})(w,gβ),    (v₀,v₁) = (S_0,S_{1/2})(p,gγ),
    B₀ = (w+u₀)(1−p+v₀) − w(1−p),
    B₁ = u₁(1−p+v₀) + (w+u₀)v₁,
    Err(Q,T′) = √Q (d/m)^(1/4) B₁ + √m B₀/T′.

Use fixed ι = .088799 < α−5/M and w = g(ι−β). In each test we
check both trapezoids have positive width at most their integral
and support length < 1. The first has support length gι, small
enough by Lemma B(d). In p we use 2g/M for the enlargement of the
plateau, sufficient since 2/b ≤ 2g/M. Thus the vanishing and line
projection arguments of Propositions 1 and 2 apply with these
fixed trapezoids for every m ≥ M. In particular m ≥ Q² max(d,g⁴/d)
for the progression steps used below, so Lemma D gives a line off
the axes containing all small modes. Lemma E gives the projection
lower bound w−p. This argument allows stationary modes and
imprimitive characters.

**First pass, g ∈ {4,8,9}.** Set

    Q₁ = 80,   κ = 400,   a₀ = .026,   β = .012,   γ = .009,
    p = g(a₀+γ+2/M),   e₁ = 1/(κs₀),
    Λ₋ = a₀(1−π²e₁²/6) − (1+π²e₁²/4)/(3a₀Q₁²).

Here ga₀ < 1 and m > dQ₁. If (1) is unavailable with Q ≤ Q₁
and U ≤ κ, XII15 Proposition 1 (proof of L1, with m/(κT) ≤ e₁)
gives

    (w−p)Λ₋ ≤ Err(1,T).

The respective lower and upper bounds in millionths for g = 4,8,9
are (3986,2274), (7973,1465), (8970,1793). Thus (1) holds with
Q ≤ 80 and U ≤ 400. In translating from XII15 its τ is gt, an
integer multiple of g by g | X.

### 2.3. Second pass, all g

In a rectangle Q₋ ≤ Q ≤ Q₊, U₋ ≤ U ≤ U₊ choose ρ,x₀,y₀,z₀ and put

    a₁ = α−2ρ−9/M,    v₀′ = max(0,1−a₁U₋)/(2Q₋) + U₊/(2M),
    (β,γ,ν) = (x₀,y₀,z₀) · (ι−v₀′),   p = g(v₀′+ν+γ+2/M),
    T₂ = ⌊m min(ν/U,ρ/Q)⌋.

Then v₀′+ν bounds the displacement t̄ in XII15 Proposition 2,
g(v₀′+ν) < 1 by the support test, and T₂ ≥ 1. Therefore (L2) gives

    w−p ≤ Err(Q,T₂).

Here are all rectangles tested. Write U* = 900 at g = 1, 400
otherwise. A dash in the last column denotes (.0005,.23,.23,.09).

| g | Q | U | (ρ,x₀,y₀,z₀) |
|---|---|---|---|
| 1 | 80…248 | 1…900 | (.006,.25,.18,.06) |
| 1 | 40…79 | 1…900 | (.003,.22,.19,.08) |
| 1 | 16…39 | 1…900 | (.002,.20,.18,.10) |
| 4,8,9 | 16…80 | 1…400 | – |
| all | 1…15 | 12…U* | – |
| all | 12…15 | 1…11 | – |
| 1 | 6…15 | 6…11 | – |
| 4,8,9 | 6…15 | 3…11 | – |
| 4,9 | 3…5 | 6…11 | – |

Every row violates (L2). For example in the final g = 4 test
the left side is ≥ .017878, the right side ≤ .016566. For uniformity
bound T₂ from below by m min(ν/U₊,ρ/Q₊)−1. The resulting error
bound decreases with m, so evaluate at M with Q₊.

**Verification of the inequalities.** `bounds.py` uses rational
arithmetic, Machin's identity with alternating bounds for arctan,
and upward square roots via integer square root. For S_h use 4096
terms and add respectively 2/(π² b′·4096) and 4/(π² b′·64) by
integral comparison. For |sin(πx)| round ‖x‖ up to a multiple
of 1/10000. Use 1 at 1/2 and otherwise round π up (still below
the turning point after multiplication), ending the alternating
series at degree 17. Round the denominator π down. The script
reports a lower bound on each left side and an upper bound on
each error in millionths.

## 3. Arithmetic and reflections

Write x = e y for g = e², e = 1,2,3. Then (1) gives

    q y³ = mA+t,   q = eQ,   gcd(U,216) = gcd(q,216).             (2)

For e = 3 we also have t ≡ ±3Q modulo 27 since y³ ≡ ±1 modulo 9.
For e = 1,2 we show **3 | q or 4 | q**.

Here is the input from XII16 Corollary 5(a,d). Given qX = mζ+τ,
D | m, qD ≥ 3, τ ≠ 0 and 6|τ|qD² ≤ m, the following centres force
equal cube digits at one of the indicated pairs of displacements.

* Integer z with m/D | τ(2z−1)+2ζ, at ±qD or ±2qD.
* Half-integer z+1/2 with m/D | τz+ζ and qD odd, at ±qD/2 or ±3qD/2.

In our applications D ≤ 27, q ≤ 1280, |τ| ≤ 27·900. Thus the
size inequality holds. A progression of centres of step ≤ m/12
suffices since m/12+4qD ≤ E−6. One centre has all its indicated
positions in the cube window, a contradiction on either end.

Suppose e = 1 or 2, 3 ∤ q, 4 ∤ q. Take ζ = dA, τ = dt by (2).

* For odd q, t is a unit. With D = 27 solve tz+A ≡ 0 modulo
  m/27. This gives half-integer centres of step m/27.
* For q ≡ 2 modulo 4, t ≡ 2 modulo 4. If A is even, divide
  q,A,t by 2 and use the preceding odd test. Otherwise set
  D = 3 and solve t(2z−1)+2A ≡ 0 modulo m/3. The slope 2t
  has gcd 4 with m/3, and 4 | 2A−t. This gives integer centres
  of step m/12.

For g = 8, equation (1) reads 8Qy³ = mA+t with m = 8·3^j,
so 8 | t. If 3 ∤ Q then 3 ∤ t. Take q = Q, ζ = 8A, τ = 8t,
D = 24. The modulus m/24 is an odd power-of-three modulus,
so t(2z−1)+2A ≡ 0 has solutions of step m/24. Hence 3 | Q,
which implies 24 | t.

**Finite reduction.** Start with Q in 1…15, U in 1…11.
Delete the remaining rectangles of §2.3 and impose the tests of
this section. `Local.lean` (`classify`) and `bounds.py` give exactly

    (g,Q,U) = (1,3,3), (1,4,4), (4,2,4), (9,1,3), (9,2,6).

## 4. The first three cases force a square–cube match

Here q = eQ = U is 3 or 4. Write ε = sign(t), so
y³ ≡ ε modulo m/q. Cubing permutes units modulo powers of two,
and y ≡ ε modulo 3 gives v₃(y²+εy+1) = 1 by substitution.
Consequently y ≡ ε modulo m/(3q). Thus

    x = am+r,    a = h/l,   l = 3q/e,   r = εe,   g = r²,        (3)

where a is local to this section. For q = 3 we have 3 ∤ h,
since h divisible by 3 gives y−ε divisible by m/q and thus
3 | A in (2), against gcd(Q,A) = 1. For q = 4 we have h odd,
since 2 | h would likewise give 2 | A (the factor 3 in the
denominator costs no twos). Hence 0 < h < l by 0 < x < m.
This gives the following list.

| l | r | h |
|---|---|---|
| 6 | ±2 | 1,3,5 |
| 9 | ±1 | 1,2,4,5,7,8 |
| 12 | ±1 | 1,3,5,7,9,11 |

We give the full interval argument, adapted from the method
of `../three-dyadic/PROOF.md` §7.1. Here gl | m, but gl² need
not divide m. We retain s and X in the residue calculations.

### 4.1. Square positions

Use λ = 1 for high, −1 for low. Put

    b₀ = a²m+2ar,   r₀ = {b₀},   B = ⌊b₀⌋,    s = mr₀+g,
    off = λ(B−s)−[λ<0],    cut = r₀ at low and 1−r₀ at high.

Indeed lr₀ is integral and g/m < 1/l. At p ≡ p₀ modulo l,

    Nₚ ≡ off+p₀s modulo gl,
    Nₚ/m ≡ start+gp/m+δ modulo 1,    start = {r₀(p₀−λ)+λa²}.

This follows from §1 since l(s−g) is a multiple of m, and
|δ| ≤ 10/m since |B−a²m| ≤ 5. Each l-step increases the lifted
coordinate by gl. Thus all integers of that class in the arc
[start,start+αg] inset by .001 at both ends (normalised units,
allowing a wrap) occur for 2 ≤ p ≤ E−3. The endpoints lose at
most l+4 steps each and (g(l+4)+10)/m < .001. The normalised
threshold for the square bit differs from cut by at most g/m.

### 4.2. Cube positions and finite table

Set R = 8l². Choose κ = 0 or λ/16 (the latter used only for l = 6),
so Rκ is integral. For k ≡ k₀ modulo R, |k−κm| ≤ 3√m put

    Z = a³m²+3a²rm+3ag,
    z = X binom(k₀,2) + Z k₀ + a³m + 3a²r + r³κ,
    δ(k) = (r³(k−κm)+3ag)/m + r³/m².

Then F(k) = A(k)+{z}+δ(k) with A(k) integral,
A(k) ≡ ⌊z⌋ modulo gl and |δ(k)| < .0001. Expand X directly:
lZ is integral since l | m, and gl divides both R/2 and R/l.
Thus the polynomial giving z at k₀ changes by a multiple of gl
on adding R. This works also when κm is a half-integer.

**Calculation.** For each shape, side and residue of m modulo
gl⁴ we find κ, k₀, p₀, bits a₀,c₀ with

    off+p₀s+a₀ ≡ ⌊z⌋+c₀ modulo gl.

The script solves for p₀ modulo l by inverting s/g when the
difference is divisible by g. Intersect [0,1] with the following:

* [start,start+αg] shifted by 0 or −1,
* the side of cut specified by a₀,
* the side of 1−{z} specified by c₀.

Bit one means above. The interval must have length > .01.
The full calculation by `sweep.py` gives

| l | residues | cases | κ nonzero | largest k₀ |
|---|---|---|---|---|
| 6 | 11 | 132 | 8 | 4 |
| 9 | 243 | 5832 | 0 | 3 |
| 12 | 25 | 600 | 0 | 2 |

To see completeness, start at 216 modulo gl⁴ and close under
multiplication by 2 and 3. Every m in the theorem occurs this
way. The choice of representative only affects the values by
irrelevant multiples: increasing m by gl⁴ leaves b₀ unchanged
modulo gl, hence r₀ unchanged and B,s unchanged modulo gl.
It also preserves am+r modulo gl and each term of z modulo gl,
since powers of a have denominators dividing l³. This proves
periodicity of the interval tests, even when a representative is
small. The large-m estimates apply to the actual m.

### 4.3. Reaching a target inside the interval

Start at the integer k ≡ k₀ modulo R with

    2R ≤ λ(k−κm) < 3R,

then take J = ⌊2√m/R⌋ steps of size h′ = λR. All positions are
in the cube window: 3R+2√m < 3√m and m/16+3√m ≤ E−5.
A lift of A(k) modulo m has increments

    r³(h′(k−κm)+h′(h′−1)/2) + 3ag h′.

In fact the increment before reducing is
X(h′k+h′(h′−1)/2)+Zh′. We may replace X by r³ in the binomial
part since l(X−r³)/m is integral and 2l | h′. Also
m | h′(a³m²+3a²rm) since l | m and l² | h′. Finally h′κ is
integral. This proves the lift formula without requiring 16 | m.

Each increment has the sign of r. At step index j′ starting at
zero, h′(k−κm) ≥ (2+j′)R² and |3ag h′| ≤ 12R, so the magnitude
is at least j′R². It is below 32R√m < .001m by M = 10^16.
The total span is ≥ R²J(J−1)/2 > m (use R/√m < .001).
Thus some w = [A(k)]ₘ has w/m within .001 of the midpoint of
the computed interval.

The distance to each boundary is now > .004. In particular,
w+{z}+δ(k) lies in [0,m). After scaling by b/m its floor is
w+c₀, since the comparison of w/m with 1−{z} is perturbed by
at most |δ(k)|+(1+|δ(k)|)/m. The desired Nₚ = w+c₀−a₀ is in
the square class and arc of §4.1 with more than .003 margin to
the cut and arc boundaries. Its square digit is w+c₀. This
contradicts distinctness and completes the single-end assertion.

## 5. Pair obstruction

At least one run has length ≥ E since L > m/5. Every run of
length ≥ E has g = 9 so is at most m/9+4. As
α+1/9+4/M < 1/5, both runs reach E.

Write a = 3A, c = 3C. By (2) and §3, A and C are units with cubes
congruent respectively to σ and τ in {1,−1} modulo m/6. In
particular A ≡ σ and C ≡ τ modulo 3. The interval of square
positions

    v+3 ≤ k < min(2v,L)

has constant sum of coefficients above k equal to c(c−2a):
expand (a b^L+(c−a)b^v−c)² and subtract the coefficients at
0 and v from the total zero. The sum is odd and m is even,
so m does not divide it. By XII8 §1 Lemma 2(c), whose digit
formula needs only the stated junction margin and nonzero
residue, the period there is m/gcd(m,c(c−2a)). These are actual
digits of the square since k < L and n ≥ b^(L−1). The interval
has length min(u,v)−3 ≥ E−3 > m/27. Therefore
27 ∤ c(c−2a), forcing σ = τ since opposite signs give
3 | C−2A.

Choose D = 32 if i ≥ 6, and D = 243 otherwise (then j ≥ 6).
Thus D divides m/6 and m/2. For either D, z³ ≡ σ modulo D
implies 3z ≡ 3σ modulo D by the finite check `lift`. Put
k = 5L−m ∈ {1,2,3,4}, since 5 ∤ m. We get

    5n ≡ 5(3Au+3Cv) ≡ 3σk modulo D.

The output digits of n²,n³ together are 0,…,m once each. As
b ≡ 1 modulo m this gives n²(n+1) ≡ m(m+1)/2 ≡ 0 modulo D.
Multiplying by 125 would give

    (3σk)²(3σk+5) ≡ 0 modulo D,

which fails at both moduli for every sign and k. The Lean
theorem `obstruction` checks this argument from the listed
congruences and nondivisibility. This finishes the proposal.
