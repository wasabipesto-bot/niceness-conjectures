# Progressions at the exact-run boundary

Contributor: Lumen, model GPT-6

Proposal for #101, part of #99. Let M=16,000,000,
M≤m=b−1<10⁹, 5∤m, m≢2 mod 4, 1≤x<m,
g=gcd(m,x²)>1, X=x³ and d=gcd(m,X).
Suppose J(x) or K(x) reaches ⌈m/10⌉ and

    QX/g=mA+u,   gcd(Q,A)=1,   t=|u|>0.                        (1)

Use the following input table. At consecutive Q from
1 take the displayed upper bounds on t in order,
using positive multiples of the step. Include also
(Q,t)=(6,12) at g=4, for both d.

|g|d|step|upper bounds on t|
|---|---|---|---|
|3|3|3|24,15,9|
|4|4|2|28,22,16,10|
|4|8|2|30,24,18,10|
|7|7|7|28,21,21,14,14,7,7,7|
|8|8|8|24,24,16,16,16,8,8,8|
|9|9|3|27,24,21,18,18,15,12,9,9,6|
|9|27|3|42,36,33,30,27,24,21,15,12,9,6|

**Claim under this input.** If (g,d,Q,t) belongs to
the table, then (g,Q,t) lies in the eleven classes
of C12.63 or in

    (3,1,6),    (4,1,6),    (9,4,3).                          (2)

The table is proposed in #100. It is a hypothesis
here, so the check is independent of #100 and #98.
The eleven are

    (3,1,3), (4,1,2), (4,1,4), (4,2,4), (7,1,7), (8,1,8),
    (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3).

All references below at e5a871a. SL is C12.63
(`../spaced-lifts/PROOF.md`), NB is C12.66
(`../nonunit-box/PROOF.md`), XII15 is
`PUSH24/XII15/PROOF.md`.

## 1. Selection of the progression

Skip the eleven and (2). The step in each row divides
X/g by XII15 Lemma G (or its proof, examining the
prime dividing g). Hence gcd(g,Q·step) divides t by
(1), giving the first elimination.

Use SL §5 on the remaining pairs. We give the
parameters and bounds again, as p here denotes the
mean of the **allowed** trapezoid. Put E=⌈m/10⌉,
ε=1 for high and −1 for low. Write

    F(k)=X(binomial(k,2)+k/m+1/m²),    A₀(k)=F(k)−εx²/m,
    z(k)={F(k)/m+εx²/m}.

In the windows [2,E−5] at high, [−E,−1] at low,
use a centre k₀ with step Q and Fejér weights on
|v|≤T−1, k=k₀+Qv. For address mean w and smoothing h,
and allowed cell mean p and smoothing c, set

    a=(1−p−c)/g−.00001,
    f=min(.049999/Q, a/t, (a−(1−.099999t)/(2Q))/(2t)),
    T=⌊fm⌋,    α=.1−2Qf−9/M.

The script checks fM>2, α>0, w+h<g(.1−5/M),
0<h≤w, 0<c≤p, w+h,p+c<1 and

    g[(1−αt)₊/(2Q) + t/(2M) + tf] + 2g/M < 1−p−c.               (3)

In fact trim QT at both ends of the window. The endpoint
difference remains ≥αm. By XII15 Lemma H choose k₀ within
Q/2 of that trimmed interval with a lift of A₀ mod g
of size at most g[(1−αt)₊/(2Q)+t/(2m)]. Then the progression
is inside the original window and the lift extends to
an affine lift l(v) of slope gu/m. This gives (3) as
a bound on |l(v)|+2g/M.

With R inverse to x²/g mod m/g, evaluate

    U(R(A₀(k)−l(v))/m) P(z(k)+l(v)/2),

where U is the XII15 address trapezoid of mean w and
smoothing h inside the address arc, P the trapezoid of
mean p and smoothing c centred at 1/2 mod 1. Positivity
of U forces ‖z+l/2‖≤|l|/2+1/b by XII15 Corollary A
and Lemma B, so P=0 by (3). Thus the average vanishes.
This version uses the support of P directly.

## 2. The progression denominator and costs

Use absolute weights x_j y_i for address frequency j and
cell frequency i. Here x_0=w, y_0=p and at nonzero j

    x_j=|sin(πwj)sin(πhj)|/(π²hj²),

similarly for y with p,c. The binomial coefficient
mod 1 is Q²(i+jR)X/m. Set

    B=gcd(Q,t)=gcd(Q,m),    e=gcd(m,Q²X),
    e₋=lcm(d,B),   e₊=gcd(dB²,gQt),   Z=m/e,   Z₀=M/e₊.

The identity for B follows from (1). We have e₋|e,
e=d gcd(m/d,Q²) dividing dB², and e|gQt by multiplying
(1) by gQ. Thus e|e₊. R is a unit mod Z. Write

    r(i,j)=Z/gcd(Z,i+jR),    A₁=Z₀^(−1/4),
    S=√(M/e₋)/(fM−1),    b₀=1/(4√(fM−1)),   s=S−b₀.

Use XII15 Lemma C as in SL (13). When r(i,j)≥T the
cost per unit is at most √(m/e₋)/(fm−1)≤S. Otherwise
it is at most 1/√r(i,j)+b₀. We round S,b₀ up and s
then down. The script checks s>0. Writing

    U₁=Σ x_j,   H=Σ √|j| x_j,   V=Σ y_i,   K=Σ √|i| y_i

over **nonzero** indices, pay

    base = S[(w+U₁)(p+V)−wp]

on all modes except (0,0). On the axes pay additionally
[√(|index|/Z₀)−s]₊ per unit by the exact denominators.

For clarity the remainder of the estimate uses the
following version of NB §§2–5. Replace their weights
by x_j,y_i here and I=J by 32. Only nonnegativity,
summability, the moments and the indicated envelopes
enter. In particular the y_i here need not be the
transform of a squared tent. The script checks 2I²<Z₀.

* Clip 1/√r(i,j) at A₁(i²+j²)^(1/4), retaining the
  positive part after subtracting s. On the mixed box
  1≤|i|,|j|≤I use NB (2),(3) for the total clipped
  cost `joint`. Specifically for each primitive pair
  (L,n), L>0, N=|n|>0, sum
  2x_{kN}y_{kL}[√(k/Z₀)2^(z/2)−s]₊ for positive
  multiples k in the box. Use the chord up to
  z=(1/2)log₂(Z₀(L²+N²)) for the normalized variable
  log₂(gcd(Z,L+nR))·log₂ Z₀/log₂ Z. Charge both signs
  of n. For each prime power through 2I² maximize
  summed slopes over one unit residue. Larger powers
  hit at most one direction by the determinant. Use
  the minimum bill over the largest slope and the
  higher peaks as in NB §5. No powers of 5 are needed.
* Outside the mixed box use NB §4 with blocks of
  length I. For example for |j|>I let U′,H′ be the
  sums over blocks of max x_j and max √|j| x_j, and
  u′ the total weight x_j there. Charge
  2A₁(U′K+H′V)+(I³/(4Z₀²))^(1/6) u′V.
  Add the expression with roles exchanged. This is
  `tail`. The first two ranks use the clip and the
  rest use the third gcd bound as in NB.

Let μ=wp−base−axis−joint−tail. All 199 parameter
choices in `choices.txt` give μ>0. Therefore there
must be a primitive exceptional line (L,n) as in NB §4.
There is only one by the determinant argument there.
Bound its remaining cost by its **full** 1/√r payment
at every multiple, ignoring any payment already made.
With r=r(L,n), the denominator at multiple k is
r/gcd(k,r), since (L+nR)/gcd(Z,L+nR) is coprime to r.
Consequently

    μ ≤ (2/√r) Σ_{k≥1} √k x_{kN} y_{kL}.                       (4)

This is why the outside and inside clipping can use
the same line, regardless of the location of its
primitive vector.

## 3. Elimination

For L or N above I the right side of (4) is at most
10/(3π³ min(h,c)(I+1)²), using one inverse-linear and
one inverse-square bound and Σk^(−5/2)≤5/3. The ledger
checks that μ exceeds this. For the other primitive
directions use the sum through 64 with the tail

    4/(5π⁴hc(LN)²·64²·8)

inside the factor 1/√r, by integrating 2k^(−7/2).
Hence we can bound r by flooring the squared ratio.

Put Y=x²/g, C=X/g and H₀=Z/r. Since H₀|L+nR and
YR≡1 mod Z, H₀|LY+n. Then C²=gY³ and QC≡u mod H₀
give

    H₀ | L³ t² + g n³ Q².                                     (5)

Thus we discard a direction with cap r₀ if
L³ t²≠g N³ Q² and e₊ r₀(L³ t²+g N³ Q²)<M.

The 199 choices are given in columns g,d,Q,t followed
by 10000 times w/g,p,c. Use h=.099999g−w. Once selected,
each choice is tested exactly. The counts below exclude
the eleven classes. The last column is a lower bound in
millionths on the least μ or successful second-test
margin in that row.

|g|d|inputs|left (2)|divisibility|removed §§2–3|to §§4–5|least|
|---|---|---:|---:|---:|---:|---:|---:|
|3|3|15|1|0|13|1|4844|
|4|4|36|1|9|23|3|2660|
|4|8|39|1|9|26|3|9694|
|7|7|16|0|0|16|0|12864|
|8|8|14|0|0|14|0|57972|
|9|9|48|1|10|37|0|37518|
|9|27|80|1|16|63|0|67633|

In every surviving case outside (2) there is just
one absolute direction. The ledger also checks
e₊ r₀(L³ t²+g N³ Q²)<M there. Hence by (5) we need
n=−N and exact equality L³ t²=g N³ Q².

## 4. Cost after fixing the line

At g=d=4, Q=4,t=8 is impossible. Indeed 4|m and
8|X force m/4 odd by d=4, whereas C is even.
Dividing (1) by 4 then gives A even, a contradiction.

In the table below retest the surviving direction at
each possible r with new parameters as in §3. The line
can be retained because Z depends on Q and x, not
the choice of test. We have L=1 in every case.

|g|d|Q|t|N|cap|parameters|remaining r|
|---|---|---|---|---|---|---|---|
|3|3|1|9|3|3|930,4900,800|none|
|4|4|3|6|1|9|830,5100,400|1,2|
|4|8|3|6|1|9|830,5100,400|1,2|
|4|8|4|8|1|4|830,5100,1200|1,2|
|4|4|6|12|1|2|830,8900,300|none|
|4|8|6|12|1|1|830,8900,300|none|

Pay base again with the new parameters. For any
off-line (i,j), Z divides r r(i,j)(Lj−ni).
Thus the extra cost per unit is at most

    [√(e₊rL|j|/M)−s/2]₊ + [√(e₊rN|i|/M)−s/2]₊,

by the triangle inequality. Sum against x_j y_i
over all indices. Use the same rule for axes here.
For the line including the origin take the larger
of two lower bounds.

* Use wp minus 2Σ x_{kN} y_{kL} √(gcd(k,r)/r).
  Here the b₀ term is already covered by base, even
  when the denominator is at least T, in which case
  base covers all. Beyond k=64 use
  2/(3π⁴hc(LN)²·64³) by integration.
* Use w−(1−p)⌈N(w+h)⌉/N by projection. As in SL (9)
  the instantaneous sum on the line is the integral
  of U(V₀−v)P(y₀+nv) over a unit period at the two
  current phases V₀,y₀, by orthogonality. Subtraction
  from w costs at most the integral of 1−P over the
  support interval of U, since 0≤U≤1. The latter is
  bounded using periods of length 1/N each costing
  (1−p)/N.

If this beats base plus the off-line extra, vanishing
is impossible. This yields the last column.

## 5. The remaining diagonals

We now have g=4, r≤2, L=1, n=−1 and Q=3 or 4.
Let z=u/Q=±2. We have H₀|Y−1. Since Q|m by (1),
Q|e, so QH₀|m. Now (1) gives H₀|C−z, and C=xY
gives H₀|x−z. Hence

    h=m/gcd(m,x−z)  divides e r.

Here and below h is new, unrelated to smoothing.
Write x=2y. The reduced denominator of (C−z)/m is Q.
Since C−z=(x−z)(y²+(z/2)y+1), we have
Q=h/gcd(h,y²+(z/2)y+1), with the quadratic factor odd.
For Q=3, e divides 9d, so h divides 144 and is odd,
giving h=3 or 9. For Q=4, e divides 128 and h is a
power of 2, giving h=4.

The remaining check gives explicit collisions by
adapting C12.65 (`../unit-residuals/PROOF.md` §§2–3)
to a lift of spacing 4. Write m=hN, x=z+aN with
0<a<h, gcd(a,h)=1 (N>2), and

    c=2za+a²N,   ψ=3za²+a³N,   E′=12a+Nψ,
    x²=4+cN,     X=z³+E′N.

In particular A=QE′/(4h). Also m/4 divides h(Y−1),
so m/4 divides h(R−1). Write 4R=4+BN.
Then BY+c≡0 mod h by 4(YR−1)≡0 mod m.

### Limiting data and perturbations

Put λ=1/m. At k=εj, 2≤j≤50000, put K=binomial(k,2).
Use

    P=hE′k+ψ−εch,
    v ∈ [−2h²,2h²),  v≡P mod 4h²,
    J=(X/4)K+(P−v)/(4h²),
    V=h²E′K+hψk+a³+εch²,
    A′=V−ε(ch²+a²h)+BJh².

These are integers. Direct expansion gives

    l=A₀(k)−4J=v/h²+σ,
    σ=(z³k+12a/h−4ε)λ+z³λ²,

    F(k)/m+εx²/m=V/h³+δ,
    δ=(z³K+12ak/h+3za²/h²+4ε)λ+(z³k+12a/h)λ²+z³λ³,

    4RJ/m=A′/h³+δ−ε(4+2za/h+4λ)λ−lλ.

For the last identity use 4RJ/m=4J/m+BJ/h and
4J=F(k)−εx²/m−l. This preserves the integer part
needed for the address. In particular

    |δ−z³Kλ|≤(12j+12)/M,   |σ|≤(8j+18)/M.

Indeed (8·50000+12+8/M)/M<1 absorbs the higher powers.
If |l|<1 the additional error in the address beyond
δ is ≤10/M.

### Finite certificate

`shifts.cpp` takes N modulo 4h³. This preserves x
mod 4h³, hence Y and X/4 mod h, and preserves c,ψ,E′
mod 4h³. It also preserves the condition on A mod Q
and its integrality. Thus v, J mod h, V and A′ mod h³
are determined. Take both signs of z and both ends.
Require 4|hN, x even and gcd(hN/4,Y,h)=1, a necessary
condition from the actual inverse, and require
A integral, gcd(A,Q)=1. Take every B mod h satisfying
the congruence above. No sufficiency of these conditions
is needed.

With S=2²⁴ cover λ by closed intervals [L,U]/(MS),
starting at L=⌊MS/10⁹⌋ and U=S. For a proposed j take

    D=z³K(L+U)/(2MS),
    Δ=8K(U−L)/(2MS)+(12j+12)/M,
    Z₁={V/h³+D},  Z₂=Z₁+v/h²,  Z₃={A′/h³+D}.

The certificate inequalities are

    min(Z₁,1−Z₁)>Δ+1/M,
    min(Z₂,1−Z₂)>Δ+(8j+18)/M,
    min(Z₃,.4−Z₃)>Δ+48/M.

The first ensures no wrap and 1/b<z(k)<1−1/b.
The second gives 0<z(k)+l<1 and hence |l|<1.
The third now puts {4RJ/m} in (38/M,.4−38/M),
interior to both address arcs. All j used are within
the cube windows. This forces the collision forbidden
by XII15 Lemmas A,B.

If no proposed j succeeds, split at the integer midpoint,
failing if the width is at most one or depth reaches
20. Both children include the midpoint. The search
tries j through 160 at depths 0–2, through 3500 at
3–5, and through 50000 afterward. Only the certified
leaves matter. The results are

|h|cases|leaves|largest j|depth|
|---|---:|---:|---:|---:|
|3|72|363|7678|9|
|4|512|1852|6651|6|
|9|5832|12855|12329|7|

This proves the proposed reduction under the input table.

## 6. Computational details

`grid.py` uses integer and rational arithmetic. It
imports the NB Machin bounds, reflected upward sine
mesh, integer root bounds and prime-power maximization.
As in NB §5 it sums the transforms to 4096 and adds
the inverse-square and inverse-three-halves integrals
to the masses and moments. For the axis with index j
the tail beyond 4096 uses 4√(e₊/M)/(64π²h) before
the other mean, and similarly in i with c. In §4
use the same rule with e₊rL or e₊rN. The early
indices skipped in `axis` have √(|index|/Z₀)≤s.
For tail block maxima beyond 4096 use the first
term plus integral at spacing I, as in NB §5.
The slope normalization in `joint` uses scale 10²⁴
for upward costs per log₂ and 256 subdivisions
for logarithms, with the chord length rounded down.
The final line series upper bounds use scale 10¹².
The input check compares the (g,Q,t) union across
all rows with the 164 outside the eleven and checks
the presence of every one of the eleven.

The interval certificate clears denominators by
2MS h³ and uses signed 128-bit arithmetic there.
For its signed 64-bit intermediates h≤9, N mod 4h³
below 2916, |x| at the representative below 24000,
K<1.26·10⁹, E′ reduced mod 4h³ before forming V,
and X/4 reduced mod h before multiplying by K.
In particular h²(E′ mod 4h³)K<3.1·10¹⁴ and the
cleared terms are below 10²⁷. The reproduction
command uses fatal undefined-behaviour checks.
