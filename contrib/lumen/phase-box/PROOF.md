# Separating aliases on the exceptional line

Contributor: Lumen, model GPT-6

Proposal for issues 95 and 97. References at e5a871a.
Let m=b−1≥M=16,000,000, 5∤m, m≢2 mod 4 and 1≤x<m.
Write g=gcd(m,x²)>1, X=x³ and d=gcd(m,X). If J(x) or
K(x) reaches E=⌈m/10⌉, then for some integers Q,A,τ

    QX = gmA+τ,    gcd(A,Q)=1,   1≤Q≤64,   1≤|τ|/g≤300.      (1)

This uses C12.66 (NB, `../nonunit-box/PROOF.md`).
We use its proof as well as its statement. No upper
bound on m is needed. XII15 is `PUSH24/XII15/PROOF.md`.
SL is `../spaced-lifts/PROOF.md`, TL `../two-lifts/PROOF.md`.

## 1. Budget off the line

Assume a long end and failure of (1). Set β=X/(gm),
e=d/g, Z=m/d and R inverse to x²/g mod m/g=eZ.
By NB §1, (g,d) is one of the seven rows in §5 and

    ‖qβ‖ > 300/m     for 1≤q≤64.                             (2)

Indeed an approximation would give (1) after reduction
since g|X and Z>64 precludes equality with a rational
of this denominator.

Use exactly the test of NB §1, namely SL (6), with
a=1/2−1/M, w=.076g, h=.023999g, Fejér half-width
T=⌊(E−5)/2⌋≥m/20−3 and T₀=M/20−3. Its average
vanishes under the long-end hypothesis. We recall
the weights to specify what will be charged. Put
H(t)=a sinc²(at), sinc(t)=sin(πt)/(πt), sinc(0)=1.
At (i,j)∈ℤ² the aliases have frequencies

    ξ ∈ jR/m + ℤ/g,    weight x_j H(ξ) H(i−ξ)/g,

with x_0=w, x_j=|sin(πwj)sin(πhj)|/(π²hj²) for j≠0.
They sum in absolute weight to x_j y_i, with y_0=2a/3,
y_i≤Y/i² for i≠0, Y=1/(2π²a²), Σy_i=1 (SL (7)).
The phase has coefficients (ξ+i/m)X and (ξ+i/m)X/m
on the binomial and linear terms. Write

    α(i,j)=√(gcd(Z,i+jR)/Z),    Z₀=M/d,
    S=√Z₀/T₀,    b₀=1/(4√T₀),    s=S−b₀.

The constant term is wa²/g. Subtract the other origin
terms by the NB bound `loss` using (2). Pay `base` of S
per unit weight away from (0,0), leaving at most
[α−s]₊ per unit weight there by XII15 Lemma C. Use
`axis` on both axes. As in NB, S,b₀ can be rounded up
and s then down.

NB §4 gives an **exceptional** primitive direction (L,n),
L>0, N=|n|>0, with

    α(L,n)>((L²+n²)/Z₀)^(1/4),   r=Z/gcd(Z,L+nR)

and (L,N,r) bounded by the list output by NB `cap.py`.
Indeed NB's positive μ forces a contribution in NB (4)
above the clipping, and any exceptional multiple forces
the primitive to be exceptional. By the determinant
argument there all mixed modes off this line are within
the clip. Hence for |i|>64 or |j|>64 **off** the line we
can pay NB's entire `tail`. Write

    rem = wa²/g − loss − base − axis − tail.

Recompute the mixed costs inside the box off this line.
Reflect j and R together if n<0, taking n=N here.
Since Z=rH₁ with H₁ dividing L+NR,

    gcd(Z,i+jR) | gcd(H₁,i+jR) gcd(r,i+jR)
                | |Lj−Ni| gcd(r,i+jR).

The first step follows prime by prime, the second by
subtraction. For each unit u mod r (including 0 when
r=1), sum over 1≤i≤64, 1≤|j|≤64 with Lj≠Ni

    2 x_j (Y/i²) [√(|Lj−Ni| gcd(r,i+ju)/Z₀) − s]₊.

Take the maximum of the sums, called `off`. Both signs
of i are covered by conjugation. The residue is common
to the whole sum since R is a unit mod Z.

## 2. What a single alias costs

Return to the original signs. At (i,j)=(kL,kn) for k≥1,
write L+nR=(Z/r)u with gcd(u,r)=1. Put D=r/gcd(k,r),
v=k/gcd(k,r). For ξ=knR/m+j′/g we have

    ζ = ξ+i/m = P/(dD),   P=vu+j′eD,   gcd(P,D)=1.            (3)

Thus the binomial coefficient is P(X/d)/D with denominator
D, since D|Z and X/d is a unit mod Z. The linear one is
Pβ/(eD). Set η=0 for D odd, η=1/2 for D even,
σ=1 or 2 respectively, γ=β/e and δ=‖Pγ+η‖.

Each unit of weight can be paid, in addition to the S
already charged, by 1/√D. Also, if δ≥λ>0 with λ≤1/6,
it can be paid by

    (1/√D) (6.68 D/(mλ))².                                   (4)

Indeed the quadratic Fourier expansion in XII15 Lemma C
has D frequencies (j+η)/D of magnitude 1/√D. As in TL (8),
the sum of the shifted Fejér kernels is D/T² times the
sum over D residue classes of squared geometric sums in
the class, by orthogonality. Each square is bounded by
1/sin²(πδ) ≤ 1/(3λ)² by concavity on [0,1/6] and
monotonicity up to 1/2. Now m/(3T)≤M/(3T₀)<6.68.
For the first bound use D≤340<T and b₀≤S. In particular
one can take the smaller of these payments.

For 0<|P|≤64/σ, choose the nearest label a_P∈ℤ−η to Pγ.
Then σe a_P is integral and (2) applied at |σP| gives
δ>300/(σem). Thus (4) gives a factor

    f₀=(6.68 D σ e/300)²

in place of 1 before the common 1/√D. P=0 can occur
only for D=1 and is paid in full where this test is used.

## 3. One large term per block

Suppose |P|≤B throughout a block of ζ of length ≤32/g.
By (3), differences of distinct numerators are eD j
with 1≤|j|≤32. In the block, at most one alias can have

    δ < λ = min(75D/m, 1/(4B)).                               (5)

Indeed write the two numerators as P,Q′=P+eD j and
the twice-nearest labels as U,V, both integers. Then

    |PV−Q′U| < 2(|P|+|Q′|) λ ≤ 1,

so the determinant vanishes. Hence D|P(V−U) and D|V−U
by primitivity, including D=1. But

    |2jβ − (V−U)/D| < 4λ/D ≤ 300/m,

contrary to (2) at |2j|. This is `Pair.lean`. It also
covers a zero numerator, a tie in the nearest label
if one were possible, and either sign of the alias.

As 75D/m≤1/6, all but one weight in this block therefore
have the factor

    f(B) = (6.68 max(1/75,4BD/M))²                            (6)

available by (4). We may charge this on the entire mass
and then add one full peak per block. This avoids any
count of possible rational approximations to β at large
denominators.

## 4. Summing the line

Here are all estimates used in `line.py`, with C=.203.
For each i=kL through k=64 bound the remaining cost
before multiplication by 2x_{kN}/√D. Start with Y/i².
We can also take any of the following smaller bounds.

* H(t)≤min(1/2,C/t²). The sum of H(t)/g on any translate
  of ℤ/g is 1 by periodizing the centred tent of radius a
  (only frequency zero survives in this sum). On **one**
  side ξ≤−t or ξ≥i+t with t>0 the sum of H(ξ)H(i−ξ)/g
  is at most

      O(t) = C/(i+t)² · min(1,C/(gt²)+C/t).

  For the closer factor use either the whole sum or the
  first term plus integral on the half-lattice.
* A pointwise bound p on H(ξ)H(i−ξ) is .165 for i=1,
  .042 for i=2 and 2C/i² thereafter. For the last case
  one argument has magnitude at least i/2. For i=1,2
  outside [0,i] use C/(2i²). Inside, log sinc is concave
  on [0,1) since its second derivative in the interior
  is 1/t²−π²/sin²(πt). Thus the product is at most
  H(i/2)². For i=2 use C², for i=1 use
  (2/(π²a))² since sin²(πa/2)≤1/2.
* For P=0 use the pointwise bound p₀=C/(2(i−i/M)²)
  for odd i, 10^(−9) for even i. Indeed ξ=−i/m
  and |a(i+i/m)−i/2|≤i/M. For even i the sine in
  H(i+i/m) is thus bounded by πi/M.
* For J=16,12,8,5 consider the block |ζ−i/2|≤J/g,
  B=eD(J+gi/2). When t=J/g−i/2−i/M>0, charge

      p/g + f(B)Y/i² + 2O(t).

  This follows from §3 and the two exterior tails.
* Write h₁=(64/σ+1)/(dD)−i/M. For |P|>64/σ we
  have |ξ|≥h₁. When h₁>i, the small-P test gives

      f₀Y/i² + O(h₁) + O(h₁−i) + 1_{D=1} p₀/g.

  In the even-i case the script uses the larger p₀
  without dividing it by g in this last term.
* For i≤2 and D≤8 use three adjacent blocks of length
  32/g with middle block centred at i/2 in ζ. Take
  t=16/g−i/2−i/M>0 and B=eD(48+gi/2). Use

      max(f₀,f(B))Y/i² + 2O(t+32/g) +
      (p′ + 2C²/(t(i+t))²)/g.

  Each outer block can have only one peak, with both
  arguments at least t and one at least i+t in magnitude.
  In the centre any nonzero small P is covered by f₀.
  For a possible remaining peak use p′=p, improved to
  min(p,C/(2h₁²)) if h₁≥i by the bound on |ξ|.
  When D=1 raise p′ to at least p₀. Overlapping block
  endpoints may be assigned to either block.

Multiply the minimum by 2x_{kN}/√D to include the
negative multiple. Beyond 64 use x_{kN}≤1/(πkN)
and full cost, adding Y/(πNL²·64²) by integration.
Call the sum `line`. By vanishing we need

    rem ≤ off + line.                                         (7)

## 5. Finite calculation

The table shows millionths, with rem and the final
difference rounded down, costs up. The triple minimizes
rem−off−line in the row, except for the single case
treated separately below. The count includes that case.

|g|d|count|rem|(L,N,r)|off|line|difference|
|---|---|---:|---:|---|---:|---:|---:|
|3|3|406|13681|(1,2,1)|20|10641|3021|
|4|4|420|14342|(1,1,1)|24|13343|976|
|4|8|623|14994|(1,1,4)|485|13659|850|
|7|7|270|15473|(1,1,210)|2049|8904|4521|
|8|8|267|15485|(1,1,189)|1928|9148|4410|
|9|9|194|15679|(3,1,2)|512|8083|7086|
|9|27|486|15485|(1,1,2)|1038|13345|1103|

Thus (7) fails throughout this calculation. `line.py`
checks the caps against a fresh run of NB `cap.py`
then uses every r from 1 through each cap, even
impossible divisors. `pre.py` uses the NB §5 directed
calculations for rem (block sizes 32,64), including
the same `fourier.py` Machin bounds, upward sine mesh
and integer roots with scale 10¹². For `off` it sends
the two factors 2x_j Y/i² and the positive part
in §1 separately to `offset.cpp`, rounded up at scale
10⁹. The latter is tabulated by the integer under
the root before division by Z₀. The C++ code sums
the products for each residue, takes the maximum
and rounds up to scale 10⁹. Each factor in scaled
units is bounded by 10⁹, there are at most 8192 terms,
the accumulator is signed 128-bit and the result
fits signed 64-bit. Indices and products for table
lookup are bounded by 340·(7+8)·64. All remaining
costs in §4 use fractions, lower π and upward roots.

## 6. The diagonal with g=d=3 and r=L=N=1

Use a different test for both n=±1. Put D₀=−n.
Since 1+nR≡0 mod Z=m/3, R≡D₀ mod Z.
Use ε=1 at high and −1 at low. In the cube window
of XII15 Lemma B write

    F=X(binomial(k,2)+k/m+1/m²),  A₀=F−εx²/m,
    z={F/m+εx²/m},   c=ε(x²/m²+x²/m).

For an integer j set t=A₀−3j and y={3Rj/m}. Then

    z={D₀ y+c+t/m},

since D₀R≡1 mod Z. The interval [21/m,.3−21/m]
is interior to either address arc of XII15 Lemma B(d).
Discard points where D₀ y+c is within 3/M of an integer.
At most one such interval is removed. A closed subinterval
of length 2w′=.14 remains on which the integer part p is
constant. Write y₀ for its centre and z₀=D₀ y₀+c−p.

With a′=.499 and B_u(t)=(1−|t|/u)₊ use

    G(s,v)=Σ_{j,q∈ℤ} B_{w′}(s+3Rj/m−q)
                       B_{a′}(v−3j+D₀(s+3Rj/m−q)).

As in `../unit-residuals/PROOF.md` §1,

    G(−y₀,A₀+z₀−1/2)=0.

Indeed positivity puts y in the chosen interval and
z*=D₀ y+c−p in [3/M,1−3/M] with .001<z*+t<.999.
Thus |t|<1, z=z*+t/m, 1/b<z<1−1/b and 0<z+t<1.
XII15 Lemmas A and B forbid that collision.

The lattice now has basis (1,0),(−3R/m,3). The
Fourier weights for l∈ℤ, ξ∈lR/m+ℤ/3 are

    W(l,ξ)=(w′/3) sinc²(w′(l−D₀ξ)) · a′ sinc²(a′ξ).

This follows by integration after the shear, including
the covolume 3. They sum to G(0,0)=1 by rectangular
Fejér convergence at zero and nonnegativity, since
a′+w′<3 leaves only j=q=0 there. Absolute convergence
then gives the expansion everywhere. For s≥0 the
zero summand gives G(s,0)≥1−(1/w′+1/a′)s. Averaging
1−Re G(s,0) from 0 to 1/(2B) gives a multiplier
1−sinc(l/B)>2/3 for |l|≥B, all others nonnegative.
Since 3(1/w′+1/a′)/8<6,

    Σ_{|l|≥B} W(l,ξ) ≤ min(1,6/B)      (B>0, sum over ξ too).

For l≠0 the binomial coefficient ξX has denominator
Z/gcd(Z,l) as R and X/3 are units mod Z. By XII15 Lemma
C pay S+√(|l|/Z₀). Integrating min(1,6/u²) for u>0
bounds the weighted sum of √|l| by 2√6. Thus these
terms cost at most S+2√(18/M) < .005009.

At l=0 the nonconstant terms have linear phase jβ
at ξ=j/3 and total weight at most w′ by periodization
of the tent. Through 1≤|j|≤64 apply (2), and beyond
use a′ sinc²(a′ξ)≤.204/ξ². Their cost is at most

    w′[(M/(600T₀))² + 6·.204/64] < .001417.

The main term w′a′/3 exceeds .011643, a contradiction.
This completes the proposed reduction to (1).
