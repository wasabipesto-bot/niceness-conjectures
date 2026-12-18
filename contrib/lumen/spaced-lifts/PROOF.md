# Spaced square lifts down to one billion

Contributor: Lumen, model GPT-6

Proposal for #89, OPEN 2(t). In this proof m = b−1,
M = 10⁹, E = ⌈m/10⌉ and long means J or K at least E.
XIIk means `PUSH24/XIIk/PROOF.md` and Ranks means
`../divisor-ranks/PROOF.md` at 5745553.

**Non-unit statement.** Suppose m ≥ M, 5 ∤ m, m ≢ 2
modulo 4 and 1 ≤ x < m. Put X=x³, g=gcd(m,x²),
d=gcd(m,X). If g>1 and x has a long end, then

    QX = gmA+τ,    gcd(A,Q)=1,    t=|τ|/g,                      (1)

for a triple (g,Q,t) among

    (3,1,3), (4,1,2), (4,1,4), (4,2,4), (7,1,7), (8,1,8),
    (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3).

**Conditional synthesis.** Together with #88, which uses
#84, and C12.59 this would exclude nice two-run numbers
for every m ≥ M. The non-unit statement is separate. I
give the bounds again here so its review can proceed
without assuming any threshold from #86 or #88.

## 1. General estimates

Assume a long end. XII15 Lemma B gives E−4 ≤ m/g so
g ≤ 10. The congruence restrictions remove 5 and 10
and force a multiple of 4 if g is even. XII15 Lemma G
gives d ≤ d₊ and the divisibilities of t below.
The final column is the goal of §§2–4, a box in which
to obtain (1).

| g | d₊ | divisor of t | Q₀,t₀ |
|---|---:|---:|---|
|3|3|3|16,80|
|4|8|2|16,80|
|7|7|7|30,100|
|8|8|8|30,100|
|9|27|3|30,100|

Write R for the inverse of x²/g modulo m/g, so Rx² ≡ g
modulo m. At averaging step q define

    e = gcd(m,q²X),    Z=m/e,    r(i,j)=Z/gcd(Z,i+jR).

This is the exact denominator of q²(i+jR)X/m. R is a
unit modulo Z since g | e. Use e₋ ≤ e ≤ e₊ as specified
at each use, put a₁=e₊/M and take a Fejér average of
half-width T ≥ fm−1 with fM > 2. For a mode of denominator
s, XII15 Lemma C gives the bound

    1/√s + √s/T ≤ 1/√s + S,   S=√(M/e₋)/(fM−1),                 (2)

by s ≤ m/e₋ and monotonicity of √m/(fm−1).

Choose one primitive direction (l,n) with l>0, n≠0
whose line contains all nonzero vectors (i,j) with
r(i,j) < √Z/√(i²+j²). Use the diagonal in case of none.
Indeed

    Z | r(l,n) r(i,j) (lj−in)                                  (3)

for any two vectors by subtraction. Two independent
small ones would violate the determinant bound, and
each axis at index j has denominator at least Z/|j|.
Write L=l, N=|n|, r=r(l,n). Use the same direction for
all tests at a given step, then start over if the
step changes.

Let x_j and y_i be nonnegative even coefficient bounds,
for the address and cell respectively, and use sums over
nonzero indices of both signs

    u = Σ x_j,    H = Σ √|j| x_j,    v = Σ y_i,    K = Σ √|i| y_i.

For mixed modes off the line the 1/√s part of (2) can
be charged at total cost

    √a₁ D (Hv+Ku)    if D² ≥ r max(L,N),                        (4)

by (3). Another bound, available without knowing D, is
Ranks §1 with the following choices. Fix j and rank
gcd(Z,i+jR) in decreasing order within blocks of i.
Use a central block 1 ≤ |i| ≤ B/2 and successive blocks
of B positive indices and their negatives. Let

    C = Σ x_j max_central y_i (i²+j²)^(1/4),
    b₀,b₁ = sums over positive outer blocks of
             max y_i and max √i y_i respectively,
    b₂ = max_central y_i,
    V₃=(a₁²B³/4)^(1/6),    V₄=min(V₃,(a₁³B⁶/27)^(1/8)).

The mixed cost is at most

    2 a₁^(1/4) [C+2(b₀ H+b₁ u)] + V₄uv + (V₃−V₄)u(b₂+2b₀).     (5)

The two leaders when off the line use
a₁^(1/4)(i²+j²)^(1/4) by the small vector definition.
Use √|i|+√|j| in the outer blocks. The third and later
bounds follow from the rank lemma in Ranks, since
1/Z ≤ a₁. We also use (5) with the two coordinates
exchanged, permitted by gcd(Z,i+jR)=gcd(Z,j+iR⁻¹).

## 2. Forcing a short direction on the full window

Let ε=1 at high and −1 at low, s=x² mod m and

    F = X [k(k−1)/2+k/m+1/m²],    A₀=F−εx²/m,
    z = {F/m+εs/m},               β=X/(gm).

Use the cube window of XII15 Lemma B, namely [2,E−5]
at high and [−E,−1] at low. Take q=1, e₋=g, e₊=d₊,
T=⌊(E−5)/2⌋ ≥ m/20−3 and T₀=M/20−3 (so S=√(M/g)/T₀).
Put a=1/2−1/M and let P(t)=(1−|t−1/2|/a)₊ on the
real line. Take the address trapezoid U of XII15 §5
with mean and smoothing (w,h)=g·(.08,.019999), placed
inside the address arc of Lemma B(d). Then

    P(z) Σ_{b∈ℤ} U(gRb/m) P(z+A₀−gb) = 0.                       (6)

A positive term requires 1/b_base < z < 1−1/b_base
with b_base=m+1, and 0 < z+A₀−gb < 1. Lemma A with
lift A₀−gb gives a collision at the square address
Rb modulo m/g. This is forbidden by Lemma B(b,d).
The fractional part defining z precedes the real-line
test. Only one lift can contribute here since g≥3.

Use e(t)=exp(2πit) for the additive character and
P̂(ξ)=e(−ξ/2) H₀(ξ), H₀(ξ)=a sinc²(aξ),
sinc(y)=sin(πy)/(πy). At address frequency j expand
the twisted periodization of P with spacing g. Its
frequencies are ξ=jR/m+s′/g for integers s′, with
coefficients P̂(ξ)/g, by untwisting and integrating
over a period of length g. Expand P(z)e(ξz) on [0,1]
at frequency i. Apart from a constant phase each term is

    Û(j) P̂(ξ) P̂(i−ξ) e((ξ+i/m)F)/g.

The binomial coefficient modulo 1 is (i+jR)X/m
since g | X. The linear coefficient is (ξ+i/m)X/m.
The essential normalization is

    (1/g) Σ_{ξ∈jR/m+ℤ/g} H₀(ξ) H₀(i−ξ) = Y_i,
    Y_0=2a/3,    Y_i=(1−sinc(2ai))/(π² a i²) ≤ Y/i²,
    Y=1/(2π²a²)   for i≠0.                                   (7)

Split the lattice into g translates of ℤ. For each
translate α+ℤ, multiply the absolutely convergent
series of P(z)e(±αz) on [0,1]. The common phase of
the products at i is e(−i/2), leaving the transform
of the centred squared tent. Integration gives the
display and |sin(2πai)| ≤ π|i|(1−2a) gives the bound.
Summing Y_i gives 1 by evaluation at the centre.
This proves absolute summability of all modes together.

**Suppose for contradiction** that ‖jβ‖ > t₀/m for
every 1 ≤ j ≤ Q₀. In (6) the constant term at i=j=0,
ξ=0 is w a²/g. The other terms there have linear phases
s′β, so by the Fejér kernel of XII15 §3 their total
cost is at most

    loss = w[(Y_0−a²/g)(M/(2T₀t₀))² + 2g³/(3π⁴a² Q₀³)].

Use the spacing assumption for 0<|s′|≤Q₀ and the
inverse fourth power tail of H₀(s′/g)² beyond Q₀.

Take x_j=|Û(j)|, y_i=Y_i. Pay

    common = √a₁ (Kw+Y_0 H) + S(w+u)

for both axes and all √s/T terms. Use the better
available of (4),(5) for W, transposing (5) to rank
in j. Then

    μ = w a²/g−loss−common−W
      ≤ (2/√r) Σ_{k≥1} √gcd(k,r) x_{kN} Y_{kL}.                 (8)

Indeed all other terms have been paid, and the
denominator at multiple k is r/gcd(k,r). Start with
(5). Bound r for each primitive pair using gcd(k,r)≤k,
then decrease the cap until the first possible r by
(8), removing that pair if none. Use the maximum of
the resulting caps times max(L,N) as D² in (4) and
repeat. Every update preserves the true line if the
end is long. Here and below costs are upper bounds and
positive margins lower bounds in millionths.

|g|B|origin|loss|common|initial (5)|final μ|D²|
|---|---:|---:|---:|---:|---:|---:|---:|
|3|22|19999|981|631|8577|17216|44|
|4|16|19999|1492|588|11517|15793|70|
|7|12|19999|1862|476|10801|16103|72|
|8|10|19999|2266|465|10109|15789|66|
|9|10|19999|2733|541|12484|14270|64|

For example g=3 gives (L,N,r cap) = (1,1,44),
(1,2,15), (1,3,4), (1,6,1), (2,1,2). `first.py`
prints all five lists.

## 3. Narrow projection at unit step

Keep the line and bounds of §2. Use the test of XII15
Proposition 1, with address and forbidden-cell data

    (w,h,p,c)=g·(.084999,.015,.052,.012),   A₁=.039999.

Specifically Λ(t)=(1−‖t‖/A₁)₊, take the nearest lift
u₀ of A₀ modulo g and evaluate U at V=R(A₀−u₀)/m.
Use the cell trapezoid P₁ of mean p and smoothing c
centred at zero at y=z+u₀/2. The product
Λ(A₀/g)U(V)(1−P₁(y)) vanishes by Corollary A and
Lemma B, since w+h < g(.1−5/M) and p−c > g(A₁+2/M).
In an individual mode the cutoff times the lift phase
has Fourier mass one by XII15 Lemma F(i) and adds
linear phases only. Thus (2) still applies. Here
x_j=|Û(j)|, y_i=|P̂₁(i)|.

If the mean of Λ is at least λ, a necessary condition
by projection onto (l,n) is

    λ (w−p b) ≤ √a₁ [H(1−p)+K w] + S(w+u)(1−p+v) + W,           (9)

where b=1 except that for L=1 we use b=⌈N(w+h)⌉/N.
Indeed the integral in XII15 Lemma E subtracts at most
p in general, and for L=1 it subtracts at most the
integral of the cell trapezoid over an interval of
length w+h in the projection variable. Each period
has length 1/N and integral p/N. Use (4) with the
individual cap for W, except as follows.

**Translates of a diagonal.** Suppose L=N=1, g=3 or 4.
Changing the sign of R if necessary, take (l,n)=(1,1).
Use Z=m/d and write Z=r h₀, 1+R=h₀u₀′ with gcd(r,u₀′)=1.
For a translate (i,i+t), t≠0, put G_i=gcd(Z,i+(i+t)R).
In any finite portion of this row there exists a
single b₀ such that

    G_i | |t| gcd(r,i−b₀).                                    (10)

To see this, let s=gcd(h₀,t)=gcd(h₀,tR). Then

    G_i = s gcd(r,A+C i),   A=tR/s,   C=(h₀/s)u₀′,

because A is coprime to h₀/s. Also gcd(r,A,C)=1.
Each d_i=gcd(r,A+Ci) is coprime to C, so C has an
inverse z modulo the product of these d_i. Use b₀=−zA.
This proves (10), including when C is not a unit
modulo r. `Translate.lean` checks the common offset
construction from an integer Bézout witness.

On 1≤|i|,|j|≤64, j≠i, take W for these modes at most

    2√a₁ Σ_{t=1}^{128} √t max_{b₀ mod r}
        Σ_i y_i x_{i+t} √gcd(r,i−b₀),

with the inner sum restricted to the box. This follows
from 1/√r(i,j)=√(G_i/Z) and reversal of both signs.
Outside the box use (4) in the form

    √(a₁r) [u_tail K + H_tail v + v_tail H + K_tail u],

with tails beyond 64. Maximize the combined bound over
all r through the cap. The maximizing r values were 42
and 70 respectively. This avoids paying √r throughout
each translate.

**Obtaining the box.** Take (q₁,t₁)=(40,150) for g=3,4,
otherwise (Q₀,t₀). If ‖jβ‖ > t₁/m for 1≤j≤q₁ then
XII15 Lemma F(ii) allows

    e₁=M/(t₁ T₀),
    λ=A₁(1−π²e₁²/6)−(1+π²e₁²/4)/(3A₁q₁²).

These are the comparisons in (9) at the worst ratio
over the surviving directions, always L=N=1.

|g|margin|cost|
|---|---:|---:|
|3|3305|2986|
|4|4407|3645|
|7|6281|4608|
|8|7178|4082|
|9|8076|5812|

Thus we have (1) in the larger box Q≤q₁, t≤t₁, after
dividing by the gcd of the index and nearest integer.
The remainder cannot be zero since m/d>40. This already
contradicts the supposition of §2 for g≥7.

## 4. Returning to the smaller box

Here is the elimination test, also used in §5. Let
(l,n),r be associated to step q, which can differ from
Q of (1), and let B₁=gcd(m,q). We have

    m/d | r B₁² g² (l³ t²+n³ g Q²).                             (11)

Indeed m | r q²(l+nR)X. Replace q² by B₁² using a
Bézout expression in q,m. Then RX ≡ gx modulo m,
so m | r B₁²(lX+ngx). Multiply by the cofactor for
the sum of cubes, giving m | r B₁² X(l³X²+n³g³).
Cancel X at cost d and multiply by Q² to substitute
QX ≡ τ modulo m. This proves (11).

For g=3,4 consider the pairs of §3 outside the smaller
box of §1. Use (11) with q=1 and the line and r from
§2, hence B₁=1. The code `bridge` checks

    d₊ g² r_cap (L³ t²+N³ g Q²) < M

for all 7,920 and 11,800 combinations respectively.
Thus L³t²=N³gQ². For the 8 and 28 remaining combinations
we can use (9) again even with the resonance, since the
cutoff mean is at least

    λ′=A₁−min(1,(M/(2T₀t))²)/(3A₁Q²)−10⁻⁵.

Indeed β=A/Q+τ/(Qgm). For 1≤j≤10⁶ not divisible by Q,
‖jβ‖≥1/(2Q) since jt/m≤.15. Each Fejér kernel there
is ≤Q²/T₀². For j=iQ in this range we have ‖jβ‖=it/m
and the kernel is ≤min(1,(M/(2T₀t))²). The nonzero
Fourier coefficients of Λ are ≤1/(π²A₁j²) with total
mass ≤1. Summing at multiples of Q gives the indicated
loss, and Q²/T₀²+2/(π²A₁·10⁶)<10⁻⁵ covers the other
terms and both tails. The two minima of λ′ are at
least .038420 and .037477 against λ≤.033393. This
contradicts (9) again.

Hence the supposition of §2 is false in every row.
Reducing as before gives (1) with Q≤Q₀ and t≤t₀.
No direction from this part is used at the new step.

## 5. Progressions

Start again at q=Q. Now B₁=gcd(Q,t)=gcd(Q,m)
since τ/g=Q(X/g)−mA and gcd(A,Q)=1. From
e=gcd(m,B₁²X) take e₋=max(g,B₁), e₊=d₊ B₁².
Use the same product as §3 with Λ omitted, on a
progression chosen as follows. Set

    a₂=(p−c)/g−10⁻⁶,
    f=min(.049999/Q, a₂/t, [a₂−(1−.099999t)/(2Q)]/(2t)),
    ρ=Qf,   ν=tf,   T=⌊fm⌋,   α=.1−2ρ−9/M.

Skip tests with fM≤2. Check α>0, w+h<g(.1−5/M),
both supports of length below 1 and

    g[(1−αt)₊/(2Q)+t/(2M)+ν]+2g/M < p−c.

After trimming QT at each end, the cube window has
endpoint difference ≥ αm. XII15 Lemma H places the
centre within Q/2 of that interval. As in the proof of
Proposition 2 the progression of step Q for |v|≤T−1
stays inside the window, with an affine lift of A₀
having slope τ/m and magnitude bounded by g times the
bracket above. This proves vanishing by Lemma B and
Corollary A, with the binomial coefficients of §1
since all terms involving the lift are linear.

Use u,H,v,K for the trapezoids as in §3. Put

    C = √a₁ [H(1−p)+Kw] + S(w+u)(1−p+v).

This covers axes and all √s/T terms in (2). Take W as
the better available of (4),(5), the latter with B=80
ranking i. A necessary condition by retaining the origin
and bounding the line separately is

    μ = w(1−p)−C−W ≤ (2/√r) Σ_{k≥1} √k x_{kN} y_{kL}.            (12)

This uses r/gcd(k,r) at the k-th multiple. For μ>0
use (12) to update upper bounds on r for each (L,N),
using minima with previous bounds at this step. Repeat
with (4) up to six times for each test. After each
test discard any direction for which

    L³t²≠N³gQ² and d₊ B₁² g² r_cap (L³t²+N³gQ²)<M,

by (11). The same directions can be tested by projection
with necessary condition w−p≤C+W as in (9).

The tests in `grid.py` take (w,h)=g·(.099999−h₀,h₀)
for h₀=.02,.03,.015, with the following pairs per h₀
for (12) in order:

    (.25,.12), (.5,.16), (.5,.06), (.68,.10), (.8,.07),
    (.9,.04), (.17,.065), (.35,.16), (.5,.24), (.125,.055).

For projection take g·(.084999,.015,p₀,c₀) with
(p₀,c₀)=(.04,.01),(.05,.01),(.08,.005) in order.
Stop at a contradiction. Skip the eleven stated
classes. The row (4,2,2) is impossible separately,
since x even and 4 | m would give 2X ≡ ±8 mod 16.
This is `parity` in Lean. Here are the counts by
last test, after respecting the divisibilities of §1.

|g|pairs|empty by (12)|empty by (11)|projection|parity|§6|kept|
|---|---:|---:|---:|---:|---:|---:|---:|
|3|416|0|415|0|0|0|1|
|4|640|315|318|1|1|2|3|
|7|420|418|1|0|0|0|1|
|8|360|359|0|0|0|0|1|
|9|990|981|4|0|0|0|5|

## 6. The last two rows at g=4

Both have t=6, Q=1 or 3. Split d=4,8. Take e₋=Qd
since Q divides m here and gcd(Q,d)=1. Use e₊=Q²d.
Keep the same setup for f,T, but take

| Q | w | h | p | c |
|---|---:|---:|---:|---:|
|1|.25|.149999|.915|.035|
|3|.39|.009999|.335|.01|

Set b=1/(4√(fM−1)), A=a₁^(1/4). In this section
alone, for any denominator s use the sharper
XII15 Lemma C bound

    max(S, 1/√s+b).                                            (13)

Indeed s≥T costs ≤S and s<T costs ≤1/√s+s^(3/2)/(4T²).
Charge every nonzero mode the baseline S, total

    S[(w+u)(1−p+v)−w(1−p)].

**Q=3.** The output after §5 has only L=N=r=1.
Use projection. By (3) the off-line 1/√s is at most
A²(√|i|+√|j|). The ledger checks b+2A²√64≤S.
Thus add to baseline just

    A² [H_tail (1−p+v) + K_tail (w+u)],

tails beyond 64. This covers (13) even if both indices
are large.

**Q=1.** Use (12). The baseline covers the b part on
the line, leaving the same series there as in (12).
For the axes b+64A²≤S, so add only

    A² [H_tail (1−p)+K_tail w]

beyond 4096. For mixed modes use blocks in i as in
(5) of diameter B=18. Pay all mixed modes up to
S′=max(S,V₃+b) by adding (S′−S)uv. This covers
rank three onward. For each fixed j and block add
twice x_j times

    max_block y_i [A(i²+j²)^(1/4)+b−S′]₊

for the two leaders. It suffices to cover those off the
line by the small vector definition. For the tails the
positive part is ≤A(√|i|+√|j|). This yields a cost E′
such that (12) holds with C+W replaced by E′. In the
finite check every surviving direction then fails (11).
The greatest upper bounds on d·16 r (36L³+4N³) are
48,222,208 and 23,715,840 respectively, with 36L³≠4N³.

|Q|d|margin|cost|
|---|---:|---:|---:|
|1|4|21250|18593|
|1|8|21250|15950|
|3|4|55000|50524|
|3|8|55000|37366|

This completes the non-unit argument.

## 7. Certification details

All computations entering the proof use integers and
rationals. As in Ranks, `fourier.py` checks upper and
lower π by alternating arctangent sums in Machin's
formula, uses scale 10¹² and rounds absolute coefficients
up. For a trapezoid (w,h) these are

    |sin(πwj) sin(πhj)|/(π²hj²)   for j ≠ 0.

Reflect sine arguments in units of π to [0,1/2] and
round up to the 1/10000 mesh. Use 1 at the endpoint,
otherwise the upper π (still giving angle below π/2)
and the Taylor upper bound through degree 17. Use the
lower π in denominators. Upper roots are from integer
roots plus one last unit or bisection. Subtracting
one last unit from `sqrt_hi` gives a lower bound.

**Sums and blocks.** For u,H sum through 4096, adding
2/(π²h·4096) and 4/(π²h·64) respectively by integration.
Likewise for cell trapezoids. The `outer` sums start
at the first index beyond their cutoff. For (7), K
is bounded by 2Y times the sum of j^(−3/2) through
64 plus its integral tail inside the factor. For block
maxima use complete blocks through t′, the last endpoint
≤4096. Beyond this, upper bounds on b₀,b₁ from the first
value plus the integral at spacing B are

    (1+t′/B)/(π²c t′²),   (1+2t′/B)/(π²c t′⌊√t′⌋)

for a cell trapezoid, replacing c by h when transposed.
In (5) the rounded upper V₃,V₄ are used as actual
rates, with V₄≤V₃ enforced before charging the excess.

In §2 compute the transposed C for |i|≤1024 using Y/i²
and all |j| through B/2, adding for the rest
4Y b₂ (1+(B/2048)²)/32 by integration. In §5 use
the original C with |j|≤4096, computing the central
maximum through |i|=24 and using
(25²+j²)^(1/4)/(25π) for all |i|≥25 by monotonicity.
Beyond |j|=4096 use the H tail times
min(p,1−p)(1+(40/4096)²), using the first sine factor.

In §6 Q=1 evaluate the leader excess exactly with
upward rounding for |j|≤256 and all cell blocks through
I=9+16·18. For blocks beyond I use 4A(H b₀+u b₁)
with the positive block tails above starting at I.
For |j|>256 on the finite blocks use
2A(H_tail b₀′+u_tail b₁′) with b₀′,b₁′ now the
sums of the ordinary and weighted maxima over all
these finite blocks, counting signs and centre.

**Directions.** In (8) bound the right side at L>32 by
2wY·3/33² and at N>32 by 2Y·(7/5)/(π²h·33²).
Use √k and respectively x_{kN}≤w or
x_{kN}≤1/(π²h(kN)²), with the zeta bounds from one
plus integral. The initial μ strictly exceeds both.
For the remaining directions sum through 128 using
Y/(kL)², adding inside the factor 1/√r a tail of
4Y/(3π L²N·128⌊√128⌋), from the inverse-linear
address bound.

For (12) outside 1≤L,N≤64 use the inverse-square
bound on the larger index and inverse-linear on
the other. The numerator after removing 1/√r is at
most 10/(3π³ min(h,c)·65²) since ζ(5/2)≤5/3.
Only update when μ strictly exceeds this. For the
remaining coprime pairs use the first 64 terms with
tail 4/(5π⁴hc (LN)² 64^(5/2)) in the numerator
by the two inverse-square bounds. Take the floor of
the squared upper ratio to μ. A zero drops the pair.
The script visits pairs in decreasing order of the
numerator bound, so can stop at the first zero.
`None` means unrestricted and differs from an empty
dictionary (contradiction).

## 8. Conditional conclusion

For m ≥ 9·10¹² cite C12.55. In the remaining interval
M ≤ m < 9·10¹², XII14 Proposition V excludes 5 | m
and m ≡ 2 mod 4. In the other bases the unit statement
of #88 and the non-unit statement above together give
exactly the hypothesis of C12.59 since M>16,000,000.
By [C12] of XII2 §0 one run of a nice two-run word,
hence one end, has length ≥ E, and the run digits are
interior by XII5 §0. The class and whole-base exclusions
in C12.59 are in their stated ranges throughout this
interval. Thus the proposed cutoff for the two-run
problem is M.
