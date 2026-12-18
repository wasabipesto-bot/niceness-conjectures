# A short direction before projection

Contributor: Lumen, model GPT-6

Proposal for #85. Write m = b−1, M = 4·10¹⁰, E = ⌈m/10⌉.
Throughout, an end is long if its length is ≥ E. XIIk
means `PUSH24/XIIk/PROOF.md` and Ranks means
`../divisor-ranks/PROOF.md`, all at 5745553.

**Proposed classification.** For m ≥ M and 1 ≤ x < m, put
X = x³, g = gcd(m,x²), d = gcd(m,X). A unit x has no long
end. Under 5 ∤ m and m ≢ 2 mod 4 every x with a long end
satisfies

    QX = gmA + τ,      gcd(A,Q) = 1,      t = |τ|/g,

for a triple (g,Q,t) among

    (3,1,3), (4,1,2), (4,1,4), (4,2,4), (7,1,7), (8,1,8),
    (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3).

The unit conclusion uses #84 for five diagonal cases.
The rest of the classification stands separately. By
C12.59 this would exclude nice two-run words down to M
without restrictions on the factorization.

The main change is to use a wide lift before trying to
make the projection positive. Even if that lift costs
too much for projection, a long end requires a large
contribution on one line. Its primitive direction must
then have small coordinates and a small denominator.
This makes all independent modes cheaper. We repeat on
the same line, then change the lift. On a progression we
also use the modulus shared by the step and the drift.

## 1. A fixed averaging step

Assume an end is long. XII15 Lemma B gives E−4 ≤ m/g
and hence g ≤ 10. Under the congruence conditions
g cannot be divisible by 5, and even g must be divisible
by 4. XII15 Lemma G gives these upper bounds on d and
divisibilities of t once QX = gmA + τ is known.

| g | 1 | 3 | 4 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| d₊ | 1 | 3 | 8 | 7 | 8 | 27 |
| divisor of t | 1 | 3 | 2 | 7 | 8 | 3 |

Let R invert x²/g modulo m/g. Then Rx² ≡ g modulo m.
At actual averaging step q the quadratic coefficients at
frequencies (i,j) are q²(i+jR)X/m in the binomial basis.
Write

    e = gcd(m,q²X),    Z = m/e,   r(i,j) = Z/gcd(Z,i+jR).

These are the exact reduced denominators. R is a unit
modulo Z since g divides e. Use q = 1, B = 1 initially.
In §4 take q = Q and B = gcd(Q,t). In both cases

    B | m,     e = gcd(m,B²X),     max(g,B) ≤ e ≤ d₊ B².        (1)

Indeed τ/g = Q(X/g)−mA so B = gcd(Q,m) by primitivity.
For any integer F, m | Q²F iff m | B²F, by writing
B = uQ+vm in one direction and using B | Q in the other.
Equivalently the common divisors with m of Q²X and B²X
coincide. The upper bound follows by cancelling d.
`compress` in `Eliminate.lean` checks the step replacement
and B | m for the signed t and a Bézout witness for Q,A.

Use the XII15 §5 trapezoids for the address U and the
forbidden cell P, with mean and smoothing width (w,h) and
(p,c). Translations are immaterial to the absolute values.
Write xⱼ = |Û(j)| and yᵢ = |P̂(i)| for nonzero indices and

    u = Σ xⱼ,     H = Σ √|j| xⱼ,    v = Σ yᵢ,    K = Σ √|i| yᵢ.

The sums include both signs. In U(V)(1−P(y)) the mixed
coefficients have magnitude xⱼ yᵢ, the axes have factors
(1−p)xⱼ and w yᵢ and the origin has weight w(1−p).
Use the Fejér average of XII15 §3 with half-width T ≥ fm−1
and fM > 2. In §3 below we multiply by a triangular cutoff
whose mean in this average is ≥ λ. In §4 below there is
no cutoff, i.e. λ = 1. In both applications the product
vanishes on the window and XII15 Lemma C bounds each
averaged nonconstant mode by

    1/√r(i,j) + √r(i,j)/T.

The reason the extra cutoff still permits this estimate
is given in §3.

**Choice of line.** Fix a line containing every nonzero
vector with r(i,j) < √Z/√(i²+j²). There is at most one
such direction since

    Z | r(l,n) r(i,j) (lj−in)                                   (2)

by subtraction, and |lj−in| ≤ √(l²+n²)√(i²+j²).
This is `determinant` in Lean. Its divisibility hypotheses
are the two denominator tests. No axis is small since
r(i,0) ≥ Z/|i| and r(0,j) ≥ Z/|j| and Z ≥ 1.
If no vector is small, choose the diagonal. Let (l,n)
be primitive on this fixed line and write

    L = |l|,   N = |n|,   r = r(l,n).

In particular L,N ≥ 1. The line depends only on q and
the digit data. It is the same for every window, centre
and trapezoid pair used at this step.

**Error excluding the line.** Put a = d₊ B²/M and use

    common = √a [H(1−p)+Kw]
             + √(M/max(g,B)) (w+u)(1−p+v)/(fM−1).

This pays for both axes using 1/Z ≤ a, and every √r(i,j)/T
term, including on the line, by (1) and monotonicity of
√m/(fm−1). For the mixed modes off the line use

    error = common + min(rank, D√a [Hv+uK]),                   (3)

where D² ≥ r max(L,N). Omit the second option if D is
unknown. It follows from (2), since off the line

    1/√r(i,j) ≤ √(r |lj−in| / Z) ≤ D√a (√|j|+√|i|).

The first option `rank` is the mixed part of Ranks §1 (1)
with the present a. Here is its specification to fix the
adaptation. Set A₁ = a^(1/4), V₃ = (a²·80³/4)^(1/6),
V₄ = min(V₃,(a³·80⁶/27)^(1/8)). Use the central block
1 ≤ |i| ≤ 40, the positive blocks 41…120, 121…200, …
and their negatives. Put

    C = Σ xⱼ max_central yᵢ(i²+j²)^(1/4),
    b₀ = Σ_positive blocks max_block yᵢ,
    b₁ = Σ_positive blocks max_block √i yᵢ,
    b₂ = max_central yᵢ.
    rank = 2A₁ [C+2(b₀H+b₁u)]
           + V₄uv + (V₃−V₄)u(b₂+2b₀).

For fixed j order the gcds gcd(Z,i+jR) in each block
from largest down. The first two positions, if off the
line, cost at most A₁(i²+j²)^(1/4) per unit coefficient
by the line definition. Use √|i|+√|j| outside the central
block. Ranks §1, rank lemma at diameter 80, bounds 1/√r(i,j)
at the third position by V₃ and at all later positions
by V₄. This proves the displayed bound even when some
of the leaders belong to the line. Only Z ≥ 1/a and the
block diameter are needed for these rank estimates.

## 2. Two uses of the same line

Call the upper bound in (3) E₀. The projection of the
product on this line is at least w−p pointwise by XII15
Lemma E before multiplication by the cutoff. Thus for
w > p a necessary condition is

    (w−p)λ ≤ E₀.                                              (4)

Alternatively retain just the origin. At multiple k of
the primitive vector the denominator is r/gcd(k,r).
Charging the nonconstant terms by absolute value gives

    μ = w(1−p)λ−E₀ ≤ S(L,N)/√r,
    S(L,N) = 2 Σ_{k≥1} √k x_{kN} y_{kL}.                       (5)

Indeed √gcd(k,r) ≤ √k and the short-average term has
already been paid. This works even if there is no small
vector, since the chosen line is charged in full.

For μ > 0 we can update upper bounds on r separately
for each (L,N) using ⌊(S/μ)²⌋. Start with unrestricted
directions. Discard zero bounds and take minima with
earlier bounds. Empty means contradiction. Otherwise
take the largest r_bound max(L,N) as D² in (3) and
repeat. The script takes at most six iterations per
test and does not need convergence. Each update preserves
the actual line with its actual r if the long end exists.
It can also use the updated bounds on another test at
this q. No line or cap passes from §3 to §4.

## 3. Forcing a resonance

Use q = 1 and the full window of XII15 Proposition 1.
Here are the needed details for the changed parameters.
For high or low take ε = 1 or −1 respectively, s = x² mod m,

    F(k) = X [k(k−1)/2 + k/m + 1/m²],
    φ(k) = (F(k)−εx²/m)/g   mod 1,   linear with slope X/(gm).
    T = ⌊(E−5)/2⌋ ≥ m/20−3,    f = 1/20−2/M.

Centre the average in the cube window (length ≥ E−6).
Lift gφ to u₀ in (−g/2,g/2] and take

    V = (R/m)(F(k)−εx²/m−u₀),    y = F(k)/m+εs/m+u₀/2.
    a₀ = (p−c)/g−10⁻⁶,    Λ(φ) = (1−‖φ‖/a₀)₊.

We check w+h < g(.1−5/M), 0 < a₀ ≤ .5,
p−c > g(a₀+2/M) and both support lengths below 1.
Place U inside the address arc of XII15 Lemma B(d), P
centred at zero. If ΛU > 0 then |u₀| < ga₀ < 1 and
the address belongs to the forced square window. By
XII15 Lemma B(b) and Corollary A we have
‖y‖ ≤ |u₀|/2+1/b < (p−c)/2. Thus ΛU(1−P) vanishes.
Each mode e(iy+jV) has the factor
e((i/2−jR/m)u₀) from this lift, using e(z)=exp(2πiz).
Multiplied by Λ this has a Fourier series in φ with
nonnegative coefficients summing to one by XII15
Lemma F(i). All it adds are linear phases. Hence the
averaged mode bound of §1 applies, with the projection
in (4) taken before this expansion.

Suppose ‖q′X/(gm)‖ > 150/m for 1 ≤ q′ ≤ 40. By
XII15 Lemma F(ii) we may take

    e₁ = M/[150(M/20−3)],
    λ = a₀(1−π²e₁²/6) − (1+π²e₁²/4)/(3a₀·40²).

First run (5) with p = .5 and c = .04. Then test
(4) with (w,h,p,c) = g·(.084999,.015,.05,.01).
The first μ (before feedback), the second (w−p)λ
and its cost are respectively lower, lower and upper
bounds in millionths. The last column is the cost
with the rank option alone, rounded up.

| g | first w,h | first μ | D² | second margin | cost | rank only |
|---|---|---:|---:|---:|---:|---:|
|1|.08499,.015|5529|40|1168|1131|7733|
|3|.25499,.045|6582|118|3506|1263|9617|
|4|.33999,.06|4155|133|4674|1597|12294|
|7|.55,.14|6985|206|8180|1205|10490|
|8|.60,.19|6817|178|9349|1034|10056|
|9|.666,.23|4364|141|10518|1447|13290|

This contradicts (4). Reduce the resulting q′ and
nearest integer by their common divisor, dividing the
remainder as well. As g | X and m/d > 40, we get

    QX = gmA+τ,   gcd(Q,A)=1,   1 ≤ Q ≤ 40,   1 ≤ t=|τ|/g ≤ 150.

No small-denominator assumption on X entered this step.

## 4. A progression and a smaller resultant

Start over at q = Q. Here B = gcd(Q,t) as in (1).
For each test write

    a₀ = (p−c)/g−10⁻⁶,
    f = min(.049999/Q, a₀/t, [a₀−(1−.099999t)/(2Q)]/(2t)),
    ρ = Qf,     ν = tf,    T = ⌊fm⌋.

Skip if fM ≤ 2. Put α = .1−2ρ−9/M. Check α > 0,

    g[(1−αt)₊/(2Q)+t/(2M)+ν]+2g/M < p−c,

and the same address and support conditions as before.
As in the proof of XII15 Proposition 2, trim QT at
both ends of the cube window. The remaining endpoint
difference is at least αm. Lemma H places a centre k*
within Q/2 of this trimmed interval, so k*+Qv is in
the original window for |v| ≤ T−1. The lift u₀ on
this progression can be chosen affine with slope τ/m
and magnitude at most the bracket times g. Hence U(1−P)
vanishes as in §3, now with the affine lift, and each
mode has quadratic coefficient Q²(i+jR)X/m. Use λ = 1.

**Elimination.** For the primitive direction of §1,

    m/d | r B² g² (l³ t²+n³ g Q²).                              (6)

Indeed m | r B²(l+nR)X by (1). Replace RX by gx modulo m.
Multiply by the quadratic cofactor of the sum of cubes
of lX and ngx to get

    m | r B² X (l³X²+n³g³).

Cancel X at cost d and multiply by Q². Substitution of
QX ≡ τ modulo m proves (6). This saves the factor from
leaving the cube uncancelled in XII15 Lemma R′, and
uses B in the denominator test while keeping Q in the
resonance. `eliminate` in Lean takes z = m/d and the
inverse of X/d modulo z. Its signed t is τ/g.

For each surviving (L,N) with r ≤ R₀, discard if

    L³t² ≠ N³gQ²   and   d₊ B² g² R₀ (L³ t²+N³gQ²) < M.

The first condition excludes zero for both relative signs,
the second bounds the absolute value in (6) below m/d.
Discarding can improve D for subsequent tests. All caps in
this section concern the same primitive line at step Q.

**Grid computation.** Skip exactly the eleven listed
triples. For each other pair, run (5) and elimination in
the order `tests` in `check.py`, stopping at contradiction
or the diagonal rule below. The parameters are

    (w,h) = g(.099999−H₀,H₀),   H₀ = .02, .03, .015 in turn,
    (p,c) = (.25,.12), (.5,.16), (.5,.06), (.68,.10),
            (.8,.07), (.9,.04), (.17,.065), (.35,.16),
            (.5,.24), (.125,.055) for each H₀.

Finally try (4) with g·(.084999,.015,p₀,c₀) and
(p₀,c₀) = (.04,.01), (.05,.01), (.08,.005), in order.
The counts give the last operation used. The line and
elimination columns include the benefit of preceding tests.

| g | pairs | empty by (5) | empty by (6) | projection | diagonal | kept |
|---|---:|---:|---:|---:|---:|---:|
|1|6000|3|5957|35|5|0|
|3|2000|0|1999|0|0|1|
|4|3000|2970|26|1|0|3|
|7|840|838|1|0|0|1|
|8|720|719|0|0|0|1|
|9|2000|1992|3|0|0|5|

**Diagonal rule, dependent on #84.** When g = 1, Q = t
and (1,1) is the only absolute direction, the positive
relative sign is impossible by (6) if 2R₀Q⁴ < M.
For Q = 1,2,3,4,5 the script obtains respectively
R₀ = 17,3,2,2,2 and checks that condition. Put ε₀ = τ/Q.
We have m | Q(X−ε₀) and m | r Q²(x²−1), the latter
by multiplying the negative diagonal denominator test
by x² and cancelling the unit X. Hence x ≡ ε₀ modulo
m/gcd(m,rQ²) by x³ ≡ x at this modulus. Thus

    h₀ = m/gcd(m,x−ε₀) ≤ rQ² ≤ 50.

For h₀ = 1 use XII15 Lemma T. Otherwise
x = ε₀ + a m/h₀ with 1 ≤ a < h₀ and gcd(a,h₀) = 1,
since m/h₀ > 2. Apply the theorem in #84
(`unit-arcs/NOTES.md` at 3daf333) as
2048(h₀²+2)² ≤ 12,820,488,192 < M.
This finishes the proposed classification.

## 5. Numerical bounds

The proof uses only rational comparisons and integer
root brackets. `coefficients.py` adapts the coefficient
and rank calculations from Ranks. Use scale 10¹², sum
through J = 4096, bound π between 3.14159265358 and
3.14159265360 by the alternating series for the two
arctangents in Machin's formula. Round the argument of
|sin(πx)|, after reflection to [0,1/2], up to the next
multiple of 1/10000 if necessary. At 1/2 use 1. Otherwise
the upper π at that mesh point still gives an angle
below π/2, and the Taylor polynomial through degree 17
bounds sine above. Round up to scale. For a trapezoid
with parameters (w,h) use

    |Û(j)| = |sin(πwj) sin(πhj)|/(π²hj²)  (j ≠ 0),

using the lower π in the denominator. The tail bounds
for u,H are 2/(π²hJ), 4/(π²h√J) by integration, and
similarly with c for v,K. Integer square roots plus
one unit in the last place or binary search give upper
root bounds. In `parts` one can use upward bounds V₃′
and V₄′ throughout with V₄′ ≤ V₃′, charging the third
term the excess V₃′−V₄′ over the common rate V₄′.

For C and |j| ≤ J evaluate the maximum through |i| = 24
and bound |i| ≥ 25 by the value at 25 of the decreasing
(i²+j²)^(1/4)/(πi) for positive i. For |j| > J use the
H tail times min(p,1−p)(1+40²/J²), by the sine bound
on the first factor and |i| ≤ 40. For the positive blocks
evaluate the maxima through the last complete block
ending at T₀ ≤ J. Bound all further maxima using the
decreasing inverse-square and inverse-three-halves
bounds at T₀, T₀+80, … . The first value plus integral
gives (1+T₀/80)/(π²cT₀²) and
(1+2T₀/80)/(π²cT₀⌊√T₀⌋) respectively.

For (5) sum up to k = 64 for each coprime 1 ≤ L,N ≤ 64.
The remaining terms contribute at most

    4/[5π⁴hc (LN)² 64^(5/2)]

by the two inverse-square bounds. For max(L,N) ≥ 65,
the inverse-square bound on the larger index and
1/(π|j|) on the other give

    S(L,N) ≤ 10/[3π³ min(h,c) 65²]

by Σ k^(−5/2) ≤ 5/3. The code only updates the list
if μ exceeds this last bound. It visits the finite
directions in decreasing order of their upper bound,
stopping when the integer cap vanishes. `None` means
unrestricted and is distinct from the empty dictionary.
A zero or inconclusive margin never discards a candidate.

## 6. Synthesis

Suppose a nice two-run number exists with m ≥ M. For
m ≥ 9·10¹² use C12.55. Below that cutoff, XII14
Proposition V excludes 5 | m and m ≡ 2 mod 4. The
classification supplies exactly the hypothesis of
C12.59 in the remaining interval. Indeed [C12] gives
total length ⌈b/5⌉ > m/5, one end must be long and
the run digits are interior by XII5 §0. C12.59 applies
the class-conditional exclusions and the whole-base
results on their exceptional shapes, all within range
since m > 16,000,000. This gives the proposed all-base
bound subject to the inputs above.
