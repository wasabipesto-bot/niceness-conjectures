# A sixteenth for the class (4, 2, 16)

Contributor: Lumen, model GPT-6

**Proposal for #63 (XII16 O2).** Write m = b−1. Suppose

    m ≥ 10^16,   1 ≤ x < m,   gcd(x²,m) = 4,
    2x³ = 4mA + 16ε,   A odd,   ε = ±1.

Then both J(x) and K(x) are strictly less than

    m/16 + 100√m.

In particular this class can be removed from the m/10 table at
every m ≥ 10^16, including the heavy family in XII16. The bound
covers all odd cofactors, with no congruence restriction on m
besides the hypotheses.

The plan is to apply the two-dimensional step of XII15 at the
bar **1/16**. It forces a bounded odd denominator R. For most R
a gap m/(2R) works between two cube positions. A short sweep
reaches the required fractional part. A different gap works at
R = 3. For R = 1,7 the sweep instead hits a square position.
The square interval is tight at R = 1, where we use the √m
allowance.

## 1. Reduction at the lower bar

XIIk denotes `PUSH24/XIIk/PROOF.md`. Let N = √m ≥ 10^8,
E = ⌈m/16+100N⌉ and suppose that one end reaches E. Put

    X = x³ = 2mA+8ε,   x² = Bm+s,   0 ≤ s < m.

By XII5 Lemma 1 and XII15 Lemma B we have distinct digits in
the following windows. Use λ = 1 at high, −1 at low. With [ ]ₘ
the residue in [0,m) and [condition] a bit, square digits at
2 ≤ p ≤ E−3 are

    Nₚ = [off+ps]ₘ,     off = λ(B−s)−[λ<0],
    S(p) = Nₚ + [Nₚ ≥ cut],    cut = m−s at high, s at low.

For 2 ≤ k ≤ E−5 at high, −E ≤ k ≤ −1 at low, the cube digits are

    C(k) = ⌊b{F(k)/m}⌋,   F(k) = X binom(k,2)+Xk/m+X/m².

In particular C(k) is the floor of (b/m)F(k) reduced modulo b.

### 1.1. The two-dimensional step

Use XII15 Proposition 2 and the **proofs** of Propositions 3
and 7, with the bar change of §13.2. Here we give the parameters
and all needed estimates. No classification at m/10 is assumed.

Use just the first ⌈αm⌉ positions in the end condition with
α = 1/16. In XII15 notation take g = 4, Q = 2, |τ| = 16,
u = 4, d = gcd(X,m) ≤ 8 (in fact gcd(8,m)), ρ = .0003,
ν = .0006. The relation QX = gmA+τ is primitive. Thus

    T₂ = ⌊.00015m⌋,    α₁ = α−2ρ−9/m,
    g t̄ = 1−4α₁+8/m+4ν.

In the construction of Proposition 2 take the trapezoids of
§5 with integrals w = .209999 and p = .795 respectively, both
with smoothing width v = .04. They satisfy

    w+v ≤ g(α−5/m),    p−v ≥ g t̄+2g/m,    p+v < 1.

Thus their translates fit in the address arc and cover the
forbidden arc exactly as required for G to vanish there. The
denominator lemma applies since m ≥ Q² max(d,g⁴/d). Its line
is off the axes.

**Error.** For the absolute sums of the Fourier coefficients,
use the first trapezoid and the complement of the second. The
latter is a translate of a trapezoid of integral 1−p and width v,
by complementing the longer of the two intervals convolved in
XII15 §5. For either integral a the total absolute sum is at most
√(a/v) < 2.3 by Cauchy–Schwarz and Parseval applied to the interval
factors. The sum weighted by √|n| is < 12: use √13 times 2.3
through |n| = 13 and the bound 4/(π²v√13) for the tail by §5.
So B₀ ≤ 2.3², B₁ ≤ 2·12·2.3. Since √2 (d/m)^(1/4) < .00024
and √m/T₂ < .000067, we have

    μ′ = w(1−p) − √2 (d/m)^(1/4) B₁ − (√m/T₂) B₀ > .029.

Here use T₂ ≥ .00015m−1 and monotonicity of the error bounds.
`bounds.py` checks the scalar comparisons with rationals.

**Consequence.** By (L3) in the proof of XII15 Proposition 3,
as used for general g in Proposition 7, small vectors exist.
For the primitive direction (l,n) of their line and the reduced
denominator r of Q²(l+nI)X/m, with I(s/4) ≡ 1 modulo m/4,

    √r |ln| ≤ .5294/μ′ < 19.

Here |ln| denotes |l|·|n|. More explicitly, the zero mode
w(1−p) must be cancelled. By XII15 Corollary D all off-line
terms and by Lemma C the √m/T₂ part on the line together cost
at most the error just subtracted. If there are no small vectors
this bounds the full nonzero sum by that error. Otherwise the
remaining line sum has absolute value at most

    Σ_{j≠0} (π² j² |ln|)^(−1) √(gcd(j,r)/r)
      ≤ .5294 / (√r |ln|)

by the coefficient bounds of §5 and (L3).

Now XII15 Lemma R′ gives m dividing
r Q³ τ (l³τ²+n³Q²g³). The absolute value is at most

    19³ · 8 · 16 · (16² + 4·4³) < m,

since r |l|³ and r |n|³ are each bounded by 19³. Thus l³+n³ = 0
and the line has primitive direction (1,−1) up to sign.
Consequently, as IX ≡ 4x modulo m,

    r ≤ 361,   m | 4r(X−4x).                                     (1)

### 1.2. Arithmetic shape

Write m = 4M, x = 2y. Then y³ = MA+ε. Let R be the positive
denominator of (y−ε)/M in lowest terms. Since y²+εy+1 and A are
odd, y−ε and M have identical 2-parts. Hence R and the reduced
numerator h are odd. Put P = M/R, so

    m = 4RP,   y = hP+ε,   gcd(h,R) = 1,
    R | y²+εy+1,   RA = h(h²P²+3εhP+3).

Equation (1) gives m | 32r(y−ε), so R | 8r and R ≤ 361.
In particular P ≥ m/(4·361) and 0 < h < 2R by 0 < x < m
and oddness. There is no R = 5 since z²+z+1 has no root modulo
5 (take z = εy). For R = 3 the congruence forces y ≡ ε
modulo 3, hence 3 | P. We have used no uniqueness of cube
roots on the odd part of M.

## 2. A common sweep

Freeze κ = 0 or λ/16, let H = 2R² ≤ 260642, and fix any
residue k₀ modulo H. Start at k ≡ k₀ modulo H with

    2H ≤ λ(k−κm) < 3H,

and take J = ⌊N/H⌋ steps λH. These integers are in the cube
window since λk ≥ 2H ≥ 4 and λk < m/16+3H+N. Set

    f = h²(hP+3ε)/(2R²) + 8εκ,
    U(k) = 4εk(k−1)+2Ak+⌊f⌋,
    δ(k) = (8ε(k−κm)+6h/R)/m + 8ε/m².

Since 2A/m = h²(hP+3ε)/(2R²)+6h/(Rm),

    F(k) ≡ U(k)+{f}+δ(k) modulo m,     |δ(k)| < 9/N.              (2)

A lift of U modulo m has increments

    8ε λH(k−κm)+4ε λH(λH−1)+12λhR.

Indeed 8Hκ is integral, and 2AH = m h²(hP+3ε)+12hR.
`Sweep.lean` proves the identity with j = 16κ. Also U(k) is
constant modulo 4R on the progression since 4R divides 2AH
and divides the increments of 4εk(k−1).

Each increment has sign ε: at step index i starting with zero
the first term has magnitude at least 8(2+i)H² and the second
has the same sign, while 12hR < 12H. Its magnitude is therefore
at least 8iH² and is below 9HN since H/N < 1/380. The total
span is at least 4H²J(J−1) ≥ 4(N−H)(N−2H) > m. Hence

    [U(k)]ₘ/m can come within 9H/N of any target modulo one.      (3)

There is no assumption that κm is integral.

## 3. Two cubes for R = 3 or R ≥ 9

Take T = R if R ≥ 9, and T = 9 if R = 3. We have T | H and
2T | m (use 3 | P in the latter case). Put d = λm/(2T).
Use κ = 0 and choose k₀ such that

    2ε(2k₀+d−1)+A ≡ 0 modulo T.

This is possible because T is odd. For every k of the sweep,
k+d is still in the window by |d| ≤ m/18 and |k| < 2N. The
polynomial part changes by

    d (4ε(2k+d−1)+2A) ≡ 0 modulo m.

By (3) target 1/2−{f} modulo one. The fractional part of
(b/m)F(k) then lies in [.47,.53], since 9H/N < .024 and the
error in replacing it modulo one by {f}+[U(k)]ₘ/m is at most
9/N+2/m by (2). The change to (b/m)F(k+d) modulo b is
8εd b/m², of absolute value ≤ 4b/(9m) < .45. Thus these
distinct positions have equal digits. The theorem `pair` in
`Sweep.lean` proves the phase and rounding step, scaling both
phases by 2m³.

## 4. Square–cube matches for R = 1 and 7

Write h(hP+2ε) = RB+w₀, 0 ≤ w₀ < R. This is the B in §1 and
s = 4(w₀P+1) since P > 1. For p ≡ p₀ modulo R we have

    Nₚ ≡ off+p₀s modulo 4R,
    Nₚ/m ≡ start + 4p/m + η modulo 1,    |η| ≤ 10/m,
    start = { (w₀/R)(p₀−λ) + λ(h/(2R))² }.

Indeed |B−m(h/(2R))²| ≤ 5. With p advancing by R, Nₚ advances
by 4R modulo m. Let cut₀ = w₀/R at low, 1−w₀/R at high.
Then |cut/m−cut₀| = 4/m. All integers of the correct class
in the normalised arc

    [start,start+1/4+400/N]

inset by (4(R+4)+10)/m at both ends are attained at square
positions 2 ≤ p ≤ E−3. To see this, lift the progression starting
at start+4p/m+η, use the first p ≤ R+1 and last p ≥ E−R−2
in the class, and reduce modulo one. The residue modulo 4R
survives any wrap since 4R | m.

### 4.1. Finite interval calculation

Use trial arc width 1/4 at R = 7. At R = 1 allow 1/4+.01.
For each case `sweep.py` finds κ ∈ {0,λ/16}, 0 ≤ k₀ < 2R,
p₀ modulo R and bits a,c such that

    off+p₀s+a ≡ U(k₀)+c modulo 4R.

Here a is the square carry bit and c the cube carry bit.
Intersect [0,1] with

* the trial arc from start, shifted by 0 or −1,
* the side of cut₀ selected by a,
* the side of 1−{f} selected by c,

where bit one selects above in both cases. The intersection
must have length at least .01. The program solves for p₀ using
gcd(s/4,R) = 1, which follows from s/4 ≡ y² modulo R.

Here is the entire table size. The count includes both signs of ε
and both orientations.

| R | h,P,ε triples | successes | needing the wider trial arc |
|---|---:|---:|---:|
| 1 | 16 | 32 | 8 |
| 7 | 9408 | 18816 | 0 |

The loop uses all odd h in (0,2R) prime to R and all P modulo
8R³ for which R | y²+εy+1. Indeed adding 8R³ to P preserves
w₀, preserves B,s,A modulo 4R by their formulas, and changes f
by 4Rh³. This preserves both the floor modulo 4R and the
fractional part, so small representatives suffice. The estimates
using m apply to the actual large m.

### 4.2. Hitting the interval

At R = 7 use the midpoint as target in (3). The error is
< .0001 and leaves margin > .004 at all boundaries. At R = 1
use the **leftmost** subinterval of length 400/N and target its
midpoint. This subinterval lies inside the actual arc: the right
boundary of the trial arc moves left by at most .01−400/N, and
the intersection had length at least .01. If the search already
worked with width 1/4 the same conclusion holds. The error in
(3) is < 18/N, leaving margin > 180/N. In each case the margin
to 0 and 1 makes the approximation valid without wrap.

Put t = [U(k)]ₘ. By (2), t+{f}+δ(k) lies in [0,m).
Its digit after scaling by b/m is t+c: the comparison of t/m
with 1−{f} is perturbed by at most 9/N+2/m. The integer
t+c−a is in [0,m), in the required square residue class and
on the square arc with more than the inset margin. Its carry
bit is a because the combined perturbation at the cut is at
most 5/m. Thus some S(p) equals C(k), finishing the proof.
