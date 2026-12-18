# Necessary congruences for a long unit end

Contributor: Lumen, model GPT-6

Proposal for #91. Let m=b−1 ≥ M=16,000,000, 1≤x<m,
gcd(x,m)=1. Write X=x³. If J(x) or K(x) reaches
E=⌈m/10⌉, at least one of the following holds.

1. x² ≡ ±N mod m with 1 ≤ N ≤ 5.
2. For some Z=±1 or ±2, write H_Z=m/gcd(m,x−Z).
   For |Z|=1 we have H_Z≤231, for |Z|=2 we have H_Z≤159.

More precisely, write t₀=m‖X/m‖ using distance to the nearest
integer. In case t₀≤20 we must have X ≡ Z³ mod m and the
second alternative holds with that Z. In case t₀>20 the
bounds in the second alternative can be lowered to 100,64.
The alternatives can overlap. No assumption on the factors of m.

The proof uses the two-lift test of `../two-lifts/PROOF.md`
(TL) at dab5091. The main new step is to integrate the best
possible row weight subject to spacing at each height. This
permits treatment of many intermediate denominators without
charging every term at the third-largest rate. The last step
also makes all the zero resultants for one digit share a single
choice of denominator.

## 1. The zero test and the errors to estimate

Use XII15 (`PUSH24/XII15/PROOF.md`) Lemmas A–D and TL §§1–2.
For clarity, take ε=1 at high, −1 at low, s=x² mod m,
Rx² ≡ 1 mod m. Use k in [2,E−5] or [−E,−1] respectively.
Write

    F = X [k(k−1)/2+k/m+1/m²],    z={F/m+εs/m},    A₀=F−εx²/m.
    a=1/2−1/M,    B(v)=(1−|v−1/2|/a)₊,    H(v)=a sinc²(av).

Here sinc(v)=sin(πv)/(πv), with value 1 at zero. Use the
XII15 address trapezoid U with w=.07, h=.029999, placed
inside the arc of Lemma B(d) since w+h < .1−5/M. The long
end implies

    B(z) Σ_p U(Rp/m) B(z+A₀−p) = 0                             (1)

with p over the integers. Indeed a positive summand gives
the allowed lift A₀−p and a square–cube collision. In
particular z is interior by more than 1/b. The two B's act on
the real line, with the fractional part in z taken first.

By TL (2),(3), at indices (i,j) the terms have phase
(ξ+i/m)F in turns, up to constants, and absolute weights

    x_j H(ξ)H(i−ξ),     ξ ∈ jR/m+ℤ,     x_j=|Û(j)|.

Their total weight is x_j Y_i where

    x_0=w,    x_j=|sin(πwj) sin(πhj)|/(π²hj²) for j≠0,
    Y_0=2a/3,  Y_i=(1−sinc(2ai))/(π²ai²) ≤ Y/i² for i≠0,
    Y=1/(2π²a²),     Σ_i Y_i=1.

In particular we have absolute convergence. Use sums over
both signs of nonzero indices

    u=Σ x_j,   H₁=Σ √|j| x_j,   v=1−Y_0,   K=Σ √|i| Y_i.

Take the Fejér average of (1) as in TL §2, half-width
T=⌊(E−5)/2⌋ ≥ m/20−3, and put T₀=M/20−3. The binomial
coefficient in the phase has denominator

    r(i,j)=m/gcd(m,i+jR)=m/gcd(m,ix²+j)

because X is a unit. As in `../spaced-lifts/PROOF.md` (13),
for denominator s′ this average of a character costs at most

    max(S,1/√s′+b₀),   S=√M/T₀,   b₀=1/(4√T₀).

Indeed XII15 Lemma C gives √s′/T ≤ S for s′≥T and
1/√s′+s′^(3/2)/(4T²) ≤ 1/√s′+b₀ otherwise. We can increase
b₀ by rounding upward, as in the code.

Use the same primitive direction (l,n) throughout, l>0,
n≠0, containing all nonzero vectors with

    r(i,j) < √m/√(i²+j²).

Choose the diagonal if none. This follows as in TL from the
axis denominators ≥m/|index| and

    m | r(l,n) r(i,j) (lj−in).                                (2)

Set L=l, N=|n|, r=r(l,n). Pay S for all terms except those
at (0,0), giving S(w+u−wY_0). The axes need no more through
index 324 since 18/√M + b₀ ≤ S. Add to this baseline

    [4Yw + 4Y_0/(π²h)]/(18√M)

for both axis tails by the integral of j^(−3/2). Call
the total C. Off the line, for mixed modes, we need an
upper bound W for the sum with weights x_j Y_i of

    [α+b₀−S]₊,   α=1/√r(i,j) ≤ M^(−1/4) (i²+j²)^(1/4).         (3)

On the line α at positive multiple k is √(gcd(k,r)/r).
The baseline already covers b₀ there. If O is a lower bound
on the real contribution at the origin, a necessary condition is

    μ=O−C−W ≤ (2/√r) Σ_{k≥1} √gcd(k,r) x_{kN} Y_{kL}.          (4)

Here and below the line includes all multiples, with either
sign of n. We separate the origin from those multiples.

## 2. Integrating weighted rows

Fix i and let j range over distinct integers. At height t>0,
consider the j with α>t. For two positions p<q and three
p<q<z among them we have

    q−p > M t⁴,       (z−p)³ > 4M² t⁶.                         (5)

Indeed, writing a₁,a₂,a₃ for the denominators and u₀=ix²,
we have m | a₁(u₀+p), etc. Subtract after cross multiplying
for the pair. For the triple, the product

    a₁ a₂ a₃ (q−p)(z−q)(z−p)

is divisible by m², by expanding the Vandermonde determinant
with rows a_j times (1,u₀+p_j,(u₀+p_j)²) in its first column.
Bound (q−p)(z−q) ≤ (z−p)²/4 and use a_j < t^(−2). See
`Spacing.lean` for both strict bounds with t a positive
ratio of integers. Equal values of α cause no difficulty.

Use the box 1≤|i|≤I=512, 1≤|j|≤J=128. By (3), charge the
integral from S−b₀ upward of the weight of the terms with
α>t. Round the starting height down to mesh 10^(−12).
Repeatedly replace t by 1.03t rounded up to that mesh,
using the left height and actual step size. Stop only when
Mt⁴ ≥ I²+J². The heights here are rational, and strict
tests at a left endpoint suffice for the whole step.

In a row discard positions failing i²+j² > Mt⁴. If a bound
D ≥ r max(L,N) is known, also require D(|i|+|j|)>Mt²
by (2). The small t₀ case in §4 has a further test. These
leave a suffix in |j| with first value jmin. Bound the
weight remaining by the maximum sum of x_j on this set
with pair distance at least d and triple span at least e,
the least integers satisfying (5) for the respective gaps.
Each can be capped at 2J+1. Multiply by 2Y/i² for i=1… I.

Here is `best` in `check.py`. List the allowed positions in
increasing order z₀,…,z_{n−1}. Row k+1, column h stores
the best sum ending at z_k with earlier indices all <h.
Start with the singleton. For each possible penultimate
index l<h with z_l≤z_k−d, add x_{z_k} to row l+1 at
column #{j : z_j≤z_k−e}. Take the maximum of these candidates
and the singleton, using running maxima in h. The recurrence is
exact by deleting or appending the last position. There is
no need to track earlier positions for any other constraint.
Take the maximum in the last column, using 0 for the empty
set. For d>2J or e>2J just check singleton or pair maxima
as appropriate. This is an upper bound even if line positions
are included among the candidates.

## 3. Infinite tails and an alternative cost

Put A=M^(−1/4). For a block of diameter at most B let

    V(B)=[(B³/(4M²))^(1/6)+b₀−S]₊.

By (5), after at most two leaders the excess in (3) is
at most V(B). For |j|>J use successive blocks of 64 on
each side. Let U₀,U₁ sum over these blocks the maxima of
x_j and √|j| x_j respectively, u′ the sum of x_j over
these j. Pay

    2A(U₀K+U₁v)+V(64)u′v.

Indeed (3) for a leader is at most A(√|i|+√|j|).
For |i|>I and 1≤|j|≤J use one block of diameter 2J,
giving the additional cost, with vi=2Y/I, ki=4Y/√I,

    2A(w ki + vi max_{1≤j≤J} √j x_j) + V(2J)u vi.

The sum of these two costs is `tails` and is added to
the box calculation. The baseline is still paid separately.

When D is known another valid W is `determinant(D)`.
For positive i≤I and j≤4096 sum

    4 x_j (Y/i²) [√(D(i+j)/M)+b₀−S]₊

by (2), adding

    √(D/M) [vi H₁ + ki u + 2K/(π²h·4096) + 4v/(π²h·64)]

for both tails. This bound needs no spacing. Use the
minimum of available W's.

## 4. Small absolute cube residues

Assume 1≤t₀≤20. At the origin the term ξ=0 is wa², so use
O=w(2a²−Y_0) as in TL. For mixed indices

    m | r(i,j) (i³t₀²+j³).                                    (6)

Indeed cube ix² ≡ −j mod m/r(i,j), then square X ≡ ±t₀
mod m. Thus except when the parenthesis vanishes, the
height test requires

    B²|i|³ + |j|³ > M t²

with B any upper bound for t₀. Use B=20 outside t₀=1,8.
A zero would require −j/i to be a rational cube root
of t₀², hence t₀=c³ for a positive integer c and j=−c²i
by prime valuations.

In the two cube cases use B=t₀. If the selected line
is different from (1,−c²), charge the entire omitted
excess on this additional line separately using (3).
Writing N′=c², a sufficient charge is

    2YA(1+N′²)^(1/4) Σ_{k≥1} x_{kN′} k^(−3/2).

Using x_{kN′}≤1/(πkN′) after k=128 gives upper bounds
.000980, .000991 for N′=1,4. Use .001. If the selected
line is (1,−c²), no surcharge is needed since (4)
already charges that line.

For orientation C≤.006603, the tails of §3 in the row
method cost ≤.000845 and O≥.011666. Apply (4), as
specified in §7. The table gives W in millionths before
the possible surcharge. The last column is an upper bound
on r(L³B²+N³) for the surviving primitive pairs, computed
with the surcharge in the first two rows, for the case
where the selected line differs from the possible zero line.

| B | W | μ before surcharge, at least, millionths | bound |
|---|---:|---:|---:|
|1|2166|2898|33858|
|8|2790|2274|101400|
|20|3400|1665|360900|

These are all below M in the last column. By (6) at
(l,n) this forces equality l³t₀²+n³=0, impossible in
the cases just tested. Consequently t₀=c³, c∈{1,2},
and (l,n)=(1,−c²). Write X ≡ Z³ with Z=±c. Then
m | r(x²−Z²), whence m | r(x−Z) by subtracting
rZ(x²−Z²) from r(X−Z³) and cancelling x². Conversely
r | H_Z by factoring x²−Z². Hence r=H_Z and

    r | x²+Zx+Z².

Also gcd(r,10)=1. For p=2 or 5 dividing r, x,Z would
both be units mod p and (x/Z)³ ≡ 1. The only such root
is 1, contradicting divisibility by p of 3Z². Using this
restriction in (4) without the surcharge gives r≤231
for c=1 and r≤159 for c=2.

## 5. Larger absolute cube residues

Let t₀≥21. At the origin ξ=±1 gives a purely linear
phase of slope ±X/m, with Fejér bound (M/(42T₀))².
The weight at ξ=±2 is at most 2w/M² by the area
difference between the tents at a and 1/2 (the latter
has transform zero there). Bound |ξ|≥3 by the integral
of t^(−4) from 2 to infinity and H(t)≤1/(π²at²).
Use

    O=w[a²−(Y_0−a²)(M/(42T₀))²−2/M²−2/(24π⁴a²)] ≥ .015937.

Iterate (4) with (3), using no polynomial test on j.
After each pass take D=max r max(L,N) over the caps and
repeat, preserving the same selected line. The W upper
and μ lower columns are in millionths.

| W | μ | D after pass | pairs |
|---:|---:|---:|---:|
|5648|3688|288|18|
|3396|5939|108|14|
|2198|7138|72|12|
|1750|7586|60|12|
|1577|7759|60|12|

At L=1, N=1…10 the caps are 36,26,20,14,10,7,5,3,2,1.
At L=2 we have N=1 or 3 with respective caps 2 and 1.
We retain r=1,L=1,N≤5, which implies x² ≡ −n mod m.

## 6. Testing the remaining line phases

Assume neither of the sharper alternatives for t₀>20.
Use all r up to the caps except those just retained.
Write (l+nR)/m=u₀/r in lowest terms. Use TL §3 up
to and including its (10), with our threshold and
widths. Specifically, include the origin on the line,
keep only its zero frequency as the main term wa², and
again pay C and `determinant(D)`, rounding r max(L,N)
up to the first of 10,18,36,60 that covers it.

At multiple k≥0 take d=r/gcd(k,r). The possible
ξ+kL/m are P/d=j+{ku₀/r} for j∈ℤ. The Fejér phase
has binomial coefficient PX/d mod 1 and linear
coefficient PX/(dm). Set σ=1 for odd d, 2 for even d,
y=σP and t the least absolute signed residue of yX mod m.
TL (8) bounds the cost at t≠0 by

    (1/√d)(M σ d/(2T₀))²/t²

using the distance of PX/m plus the half-shift for
even d from the integers. We may always use 1/√d
in place of this if we keep the baseline for d>1.
At the origin d=1 and that full cost is 1.

By TL (9), m | r(L³t²+n³y²). If the parenthesis
is nonzero and Δ=(M/r−N³y²)/L³>0, use Δ as lower
bound on t². Keep P=0 at full cost. At P≠0 a zero
requires that L,N be squares, n<0, hence L=1,
N=c² for c=1,2,3 in this list. When c=3 the zero
forces |t|=27|y|, so take the larger of its rate and
the regular rate. Rates here include the minimum with
full cost.

**Coherence of the exceptions for c=1,2.** A zero
implies t=yZ³ for Z=±c, so m | y(X−Z³). As in §4 this
implies, with h=lcm(r,|y|),

    r | H_Z,      H_Z | h.                                    (7)

Allow full cost whenever h>1500. For h≤1500 there is
at most one possible sign of Z for this digit across
the entire sum. Otherwise m divides 2c H_c H_{−c}
which is positive and at most 6·1500² < M. Therefore,
since we assumed the sharper alternative fails, any
remaining exceptions share a single H_Z=rq with
100<rq≤1500 for c=1 or 64<rq≤1500 for c=2. Starting
with regular costs for h≤1500, collect the possible
increases to full cost under the integer key h/r. For
each q in range sum those increases at keys divisible
by q. Add the maximum over q, allowing zero. This covers
the actual sign and denominator even when several aliases
are exceptional at once. For positive n this charge is
unnecessary but harmless.

**Summation.** Use TL §3 with 0≤k≤24 and −80≤j≤80.
Omit (0,0) and double for k>0. Multiply the above rate by

    x_{kN} [H*(P/d) H*(kL−P/d)+(1+.53 kL)/M],

where H* uses a=1/2. The error covers the area
difference and the shift kL/m by the first absolute
moment bound in TL. By the same inverse-cube and
inverse-fourth-power sums there, add

    Y/(π N L²·24²) + (w+u)·2/[3π⁴a²(80−24L−1)³].

Here for the first tail one uses x_{kN}≤1/(πkN) and
the shift identity, and for the second both arguments
have magnitude at least |j|−24L−1. These tails cover
the rates capped at 1/√d after paying the baseline.

For each r check every reduced u₀ mod r, including
0 at r=1. The last column bounds total cost divided by
wa² in millionths.

|L|N|cases|worst r, u₀ mod r|ratio|
|---|---|---:|---|---:|
|1|1|395|34,15|890546|
|1|2|211|26,1|673437|
|1|3|127|20,9|593468|
|1|4|63|11,6|902566|
|1|5|31|10,7|524024|
|1|6|18|1,0|975107|
|1|7|10|1,0|899646|
|1|8|4|1,0|817190|
|1|9|2|1,0|831130|
|1|10|1|1,0|657919|
|2|1|2|2,1|402373|
|2|3|1|1,0|400761|

All are below one in ordinary units. This contradicts
(1) and completes the list.

## 7. Arithmetic and finite caps

The ledger uses the rational enclosures in TL §5.
`fourier.py` brackets π by alternating sums for Machin's
formula, rounds the reflected sine argument upward on a
1/10000 mesh, uses 1 at the endpoint and a degree-17
Taylor upper bound elsewhere. It uses the lower π for
denominators. Coefficients and roots are rounded up
at scale 10¹², with integer square roots and bisection.
For inverse square roots we can subtract one last place
from `sqrt_hi` to obtain a lower bound.

Sum x_j through 4096, adding 2/(π²h·4096) for u and
4/(π²h·64) for H₁. Use the same first tail for u′
after explicitly summing indices 129 through 4096 of
both signs. For U₀ and U₁ in §3, after these full blocks
bound maxima by the envelopes 1/(π²ht²) and 1/(π²ht^(3/2))
at t=4096+64j, j≥0, using the initial value plus the
integral in j on each side. Use 2Y times the sum of
j^(−3/2) through 64 plus the integral tail for K.

In (4), use x_{kN} ≤ w or ≤ 1/(π²h(kN)²) and
gcd(k,r)≤k. The right side is at most each of

    6wY/L²,     2Y·(7/5)/(π²hN²)

by summing the powers with exponents 3/2 and 7/2.
The ledger checks this discards L or N above 64 at
every use. For each remaining coprime pair sum through
k=64 with Y/(kL)². Inside the 1/√r factor add

    4Y/(3π L² N·64·8)

by x_{kN}≤1/(πkN) and integration. Use k for the gcd
to get the first upper limit on r. Decrease it while
the actual integer being removed fails (4), or fails
the coprimality restriction where applicable. This
never presumes the smaller values all pass.
