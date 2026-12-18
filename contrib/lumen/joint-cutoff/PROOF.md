# A joint cutoff at 10^14

Contributor: Lumen, model GPT-6

Proposal for #71, OPEN 2(t). Write M = 10^14, m = b−1 ≥ M,
H = m₆ = m/(2^v₂(m) 3^v₃(m)). Call J(x) or K(x) long when
it reaches ⌈m/10⌉. XIIk denotes `PUSH24/XIIk/PROOF.md`.

**Proposed result.** Under 5 ∤ m and m ≢ 2 mod 4, a digit
1 ≤ x < m with a long end must be in one of the eleven classes
of XII15 Theorem S(a) under these congruences. In particular
there are no long unit digits (the unit proof works without
either congruence). Thus XII16 Corollary 12 would hold for
m ≥ M and H > 10,560. This part uses the argument of #70
(9a03423), with new estimates throughout. It does not assume
the old classification below its threshold.

**Conditional extension.** §5 checks the additional handoffs
to give no nice two-run word for *all* m ≥ M, subject to the
listed contributions. The extension needs #62 as well as #60
since M is below 10^16.

## 1. Reduced modulus and a centred block

Use the notation of XII15 §§1–8,

    X = x³,  g = gcd(x²,m),  d = gcd(X,m),  R (x²/g) ≡ 1 mod m/g.

Let Q ≥ 1 be a progression step. For v = (l,n) the quadratic
denominator r(v) is the reduced denominator of Q²(l+nR)X/m.
Write

    Z = m/gcd(m,Q²X),     G(l) = gcd(Z,l+nR).

Then r(v) = Z/G(l). Since gcd(m,Q²X) divides dQ²,
Z ≥ m/(dQ²). Also Z divides m/d, which divides m/g, so R
is a unit modulo Z. `Reduced.lean` proves the exact equivalence
for every multiple of the denominator, the divisibility of the
cancelled factor and the second-axis bound. In §5 we also
use this estimate for the separate-square tests of #68, where
X need not be x³. There d = 7 and R odd is enough, since Z is
a power of two.

Use the XII15 trapezoids U,P with parameters (integral,width)
equal to (w,h),(p,c). As in #70 let u,H₁ denote the absolute
sums of the nonzero Fourier coefficients of U, unweighted
and weighted by √|n|, and v,K₁ those for P with weight √|l|.
Set

    B₀ = (w+u)(1−p+v),   B₁ = H₁(1−p+v)+(w+u)K₁.

In each test d₊ is an upper bound for d, Q₊ for Q. Define

    A = (d₊Q₊²/M)^(1/4),    Y = (d₊Q₊²/M)^(1/3).

Off the small line of XII15 Lemma D the cost per mode from
Lemma C is ≤ 1/√r + √m/T, with 1/√r ≤ A(√|l|+√|n|).
Here m ≥ Q² max(d,g⁴/d) in every application of Lemma D,
since Q ≤ 80 and g ≤ 9. The same bound applies whenever
all modes under consideration are non-small.

The first term on the axes is at most A²√|n| or A²√|l|
since R is a unit mod Z. For fixed n ≠ 0 split the l-axis
into blocks

    100j−50 ≤ l < 100j+50     (j integral).

By the block lemma of #70 there are at most two l per block
with G(l) > 100 Z^(1/3). In fact the three gcds at indices
i < j < k would have product dividing
Z(j−i)(k−i)(k−j), by expanding the Vandermonde determinant
on letters i+nR, j+nR, k+nR. Each term contains two letters
and Z supplies the third factor. This argument is unaffected
by nonprimitive Q. On the other indices 1/√r ≤ 10Y.

For the two exceptions in the centre block use |P̂(l)| ≤ p
and √|l| |P̂(l)| ≤ √(p/π) by the inverse-frequency bound.
For |j| ≥ 1 we have |l| ≥ 100(|j|−1/2). Use the bounds
1/(π²c|l|²) and 1/(π²c|l|^(3/2)). Summing over j ≥ 1 costs
the first term plus the integral for a decreasing function.
The sums of (j−1/2)^(−2) and (j−1/2)^(−3/2) are at most
6 and 4√2 < 5.66 respectively. Thus over the exceptional
nonzero l at fixed n the two sums are bounded by

    a = 2p + 4·6/(π²c·100²),
    z = 2√(p/π) + 4·5.66/(π²c·1000).

For a triangular average of half-width T ≥ fm−1 the error
off the line is therefore bounded by

    min(A B₁, A²(H₁(1−p)+K₁w) + 10Yuv + A(aH₁+zu))
        + √M B₀/(fM−1).                                           (1)

Here the first entry of the minimum is the original estimate,
and √m/(fm−1) is decreasing. The last term includes the
√m/T part of the line itself when the zero mode is separated.
Projection sums on the line are never truncated. In the first
pass the extra linear factors from XII15 Lemma F(i) have
absolute coefficient sum one and preserve this estimate.

## 2. Passes and conventions for the tables

Take the actual square and cube windows of XII15 Lemma B,
with E = ⌈m/10⌉. Thus g ≤ 10. Under the two congruence
restrictions we can drop g = 2,5,6,10 by divisibility
(if m is even then 4 | m and an even x gives 4 | g).
Here are all bounds for d and divisibilities for t from
XII15 Lemma G, and the results of the first pass.

| g | d₊ | t multiple of | first margin | cost |
|---:|---:|---:|---:|---:|
|1|1|1|1186|942|
|3|3|3|3559|1264|
|4|8|2|4746|1644|
|7|7|7|8305|1594|
|8|8|8|9492|1593|
|9|27|3|10678|2183|

Margins and costs throughout are respectively lower and upper
bounds in millionths. Use XII15 Proposition 1's proof with

    a₀ = .035,   κ = 300,   Q₁ = 60,   (w,h,p,c) =
    g·(.083999,.016,.047001,.012),    Q = 1,   f = 1/20−2/M.

The half-width is ≥ m/20−3 ≥ fm−1. The margin is
(w−p) times the lower bound of Lemma F(ii), with
e₁ = M/(300(M/20−3)). If no relation exists this is at
most (1), by projection (Lemma E) and the triangular cutoff
in Proposition 1. The table gives a strict contradiction.
Thus for a new Q and some A₀,τ,

    QX = gmA₀+τ,    gcd(Q,A₀)=1,   1 ≤ Q ≤ 60,
    t = |τ|/g ∈ {1,…,300}.

Here m > 60d excludes zero. The stated lower bound on t uses
g | X.

For a second-pass rectangle Q₋…Q₊, t₋…t₊ write

    D = g [ (1−(.1−2ρ−9/M)t₋)₊/(2Q₋) + t₊/(2M) + ν ],
    f = min(ρ/Q₊,ν/t₊).

The code checks p−c ≥ D+2g/M and w+h < g(.1−5/M).
Both widths are positive, at most their integrals, and both
support lengths are less than 1. By XII15 Proposition 2's
construction (Lemma H and rounding in the chosen class)
there is a progression of step Q with the affine lift bounded
by D and half-width ≥ fm−1. The address and cell test vanishes
by Corollary A. So **projection** with Lemma E requires w−p
at most (1).

Alternatively, keep the **zero mode**. Write μ = w(1−p)
minus (1). If μ > 0 there must be a small vector. If there
were none, the nonzero modes together would cost at most (1).
For the primitive direction (l,n) and r = r(l,n), the proof
of (L3) in XII15 Proposition 3 gives

    μ ≤ 2 Σ_{j≥1} |Û(jn)P̂(jl)| √(gcd(j,r)/r) ≤ .5294/(√r |ln|).

This uses r(jl,jn) = r/gcd(j,r) and the two inverse-frequency
bounds. Thus if √r |ln| ≤ J and

    J³ Q³ |τ| (τ²+Q²g³) < M,

Lemma R′ forces l³τ²+n³Q²g³ = 0 since r |l|³ and r |n|³
are bounded by J³. In particular **t²/(Q²g) is a rational
cube**. These two tests use only the cited proofs and the
bounds above, with no old threshold assumption.

## 3. Unit table

Use the tuples (w,h,p,c,ρ,ν). The first five rows use
projection. The last keeps the zero mode. Rows can overlap.

| Q | t | tuple | margin | cost |
|---|---|---|---:|---:|
|16…60|1…13|.075,.024,.052,.019,.003,.004|23000|15361|
|8…15|1…13|.090,.0099,.070,.009,.001,.003|20000|14491|
|1…60|14…300|.080,.019,.035,.020,.006,.014|45000|15275|
|4|4|.094,.0059,.082,.0054,.0005,.0008|12000|9475|
|5…7|5…7|.089,.010,.066,.011,.001,.002|23000|7448|
|1…7|1…13|.088,.011,.5,.04,.0005,.002|44000|13563|

In the last row J = 18 works, even bounding Q,t by 7,13.
Thus t/Q is itself a rational cube. Its reduced denominator
is a cube ≤ 7, so only 1 and 8 remain possible. At (1,8)
the line is ±(1,−4), and XII15 Lemma E's refined projection
gives w−p(w+h+1/4) ≥ .048961 with (.0899,.01,.117,.01,.0005,.002),
against cost ≤ .003759. Hence Q=t ≤ 3 and the line is ±(1,−1).

Use the diagonal calculation of #70 §4 with
(w,h,ρ,ν) = (.093999,.006,.0005,.002). First cap r by
(L3) using gcd(j,r) ≤ j. Then for each proposed r, off the
line m | r r(l,n) Q²(l+n) by adding the defining congruences
after cancelling X. Thus replace the first term of (1)
by Q √(r/M) B₁, and use the exact gcd weights on the line.

|Q|p,c|zero mode|cost before refinement|cap|r left|
|---|---|---:|---:|---:|---|
|1|.493,.04|47657|5073|10|1,2,3,4|
|2|.213,.01|73977|6456|6|1,2|
|3|.13,.01|81779|7492|4|1|

The input to XII15 Proposition 5′ is unchanged. Explicitly,
with e = τ/Q = ±1 we have Q | m, X ≡ e mod m/Q, and
m | rQ²(x²−1). Thus x ≡ e mod m/gcd(m,rQ²). At Q = 1,2
the powers of two can be removed down to those in Q since
x²+ex+1 is odd and X−e = (x−e)(x²+ex+1). At Q = 3 the
denominator divides 9. Hence either x is 1 or m−1 or it
is e+a m/h with h ∈ {2,3,9} dividing m and 1 ≤ a < h.
XII15 Lemma T and Proposition 6 apply (m ≥ 10^12).
This excludes units.

## 4. Nonunit table

For g = 3,4,7,8,9 use projection with these tuples. In
the first two rows only, multiply the first four entries
by g. The corresponding costs in g order are
(27630,32908,28040,29263,36521) and
(17465,20362,18030,18007,21925), respectively.

| g | Q | t | tuple | margin | cost |
|---|---|---|---|---:|---:|
|all|8…60|1…13|.086,.013,.073,.010,.003,.004|13000g|above|
|all|1…60|14…300|.080,.019,.035,.020,.006,.014|45000g|above|
|3|1…7|9…13|.26,.039,.215,.03,.001,.002|45000|8328|
|4|3…7|6…13|.35,.049,.32,.03,.001,.002|30000|10910|
|9|3…7|9…13|.70,.10,.4,.10,.001,.002|300000|10226|

Inside the remaining box Q = 1,…,7 and t = 1,…,13 keep
the following eleven triples, listed as (g,Q,t), in units
of g in the last coordinate.

    (3,1,3),
    (4,1,2), (4,1,4), (4,2,4),
    (7,1,7), (8,1,8),
    (9,1,3), (9,1,6), (9,2,3), (9,2,6), (9,3,3).

For every other pair respecting the t divisibility and not
already excluded use the zero mode with
(.085g,.014g,.89,.035,.0005,.001). Evaluate D separately
and the error uniformly at Q₊ = 7, t₊ = 13. The script
checks D < .85 and tests that the reduced numerator and
denominator of t²/(Q²g) are not both cubes. Testing cubes
up to 9³ suffices since both are at most 441.

| g | count | zero mode | cost | J |
|---|---:|---:|---:|---:|
|3|13|28050|14157|39|
|4|19|37400|15584|25|
|7|6|65450|12855|11|
|8|6|74800|12328|9|
|9|13|84150|14906|8|

The resultant test of §2 holds in each row even with
Q = 7, |τ| = 13g in the upper bound. This eliminates
all 57 and proves the proposed classification.

**Outside the heavy family.** If n is nice, XII14 Proposition V
gives 5 ∤ m and m ≢ 2 mod 4. For two runs, XII2 §0 [C12] gives
u+v = ⌈b/5⌉ > m/5 with u ≤ K(a), v ≤ J(c). The digit of the
longer run is interior by XII5 §0. Apply the classification,
then XII16 Theorem L₀ (class digits, m ≥ 1.02·10^10) and
Proposition L′, which applies also to L₀. For H > 10,560
the only possibilities are m = GP, P prime and G = 3,4,8,9.
Now P ≥ M/9 > 44,184,955, above all four thresholds of
[C3],[C4],[C8],[C9] in XII16 §1. This proves the proposed
version of Corollary 12.

## 5. Conditional extension to H ≤ 10,560

The following are the changes required for a uniform conclusion.
The PR numbers identify the arguments under review. All numerical
comparisons below are at M or better.

* H = 1. The five boundary rows use C12.35–41 at their recorded
  thresholds (OPEN 2(c)). For 2^i 3^j with i,j ≥ 3, use #62
  (56cdd32) for M ≤ m < 10^16 and #60 (4e02bf5) from 10^16.
* H > 1. As 5 ∤ m, we have H ≥ 7. In L₀ the prime shapes are
  impossible because P ≥ M/9 would divide H. The g = 3 row
  and g = 4 except (4,2,16) in the original (g,Q,|τ|) notation
  would require H = 1. There is no g = 8 row left. The remaining
  possibilities have g = 9,4 or 7.

**Nines (#66, 1f016ba).** Apply the local theorem `nine` with
R = m/(9H). Its only large-size condition is R ≥ 50,000H,
since m ≥ M > 9·50,000·10,560². The other hypotheses follow
as in that PR from the five relations above, 3 | x, x odd
when 2 | R, gcd(6,H)=1 and R a power product of 2,3 larger
than 1. We do not need the older numerical threshold in its
application of [S]. Its collision before m/20 contradicts
the long end by XII16 §1 (E).

**Fours (#64, dd06d65).** We only seek to exclude an end
of length ≥ m/10. For (g,Q,t) = (4,2,4) replace §1.1 of #64
by the zero-mode test of §2 here at the .1 bar. With
(.35,.049,.66,.035,.001,.001) we have margin .119 against
cost ≤ .007076, giving J = 5 in the resultant test. Thus
the line is ±(1,−1) and r ≤ 22 by (L3). As R in the inverse
notation of §1 satisfies RX ≡ 4x mod m, this gives
m | 4r(X−4x), precisely the input of #64 §1.2.

Switch to the notation of that section. Its odd denominator
R divides 8r, so R ≤ 22. Its arithmetic, including 3 | P
at R = 3 and impossibility of R = 5, is unchanged. The old
sweep works at N = √m ≥ 10^7 as follows.

1. There are at least ⌈m/16+100N⌉ positions in the assumed
   end since 1/16+100/N < .1. The step H in #64 §2 (local
   to that proof) is 2R² ≤ 968, so H/N < 1/380. In
   particular its start, increment, span and window estimates
   hold, and |δ| < 9/N since 24H+12+8/m < N.
2. In §3 the targeting error 9H/N is < .024 and
   9/N+2/m < .006. Also 2N+m/18 < m/16−5. This handles
   R = 3 and R ≥ 9 by the same two-cube argument.
3. In §4, R = 7 gives 9·98/N < .0001, leaving > .004
   margin. At R = 1 use the leftmost 400/N of the certified
   interval (400/N < .01). As in #64 the target error is
   bounded by 18/N, leaving > 180/N. Both margins exceed
   9/N+2/m and the square inset and carry errors together,
   bounded by (4(R+4)+16)/m. The residue table itself is
   independent of the threshold. Thus the same square–cube
   collision follows. This argument claims only the .1
   exclusion at the new cutoff.

**Sevens (#68, 78ceb41).** Here m = 7·2^i, i ≥ 44. The
same possible partner gcds follow from m/16+4 < .085m
and 16 | m. Every relevant square period is even, so the
inverse is odd. In each application of (1), d = 7 and Z is a
power of two. The change in progression length matters.
Keep the trims, trapezoids and both bars of #68, using its
T₁ ≥ .0424m for extraction. For the other rows use
T = ⌊fm⌋, with f as follows in place of .00001.

| #68 test | f | margin | cost |
|---|---:|---:|---:|
|extraction|.0424 (lower bound)|4765|1270|
|long|.00004|44000|17744|
|short Q = 3|.00004|40000|19423|
|short Q ≥ 4|.00001|70000|52992|
|short t ≥ 14|.00001|70000|52992|
|cross, either g|.00002|30000|17616|
|interior|.00002|70000|17208|

In #68 §3 replace the additive .00001 U₀ in the lift bound
by f U₀. In its §4 the bounds are 392(f+1/M) and 245(f+1/M).
The script checks all plateaux with these changes and the
span and trim conditions. The steps for the two rows with
f = .00004 are 1 and 3 respectively. In particular the long
row still fits in trim .0001. The complement and interior
arguments use only the power of two and 7 | a,c. This
completes the proposed handoff.

## 6. Numerical verification

`bounds.py` evaluates all comparisons with rational upper and
lower bounds, without floating point decisions. It uses the
series method of #70 §5. Through N = 4096 use
|Û(j)| = |sin(πwj) sin(πhj)|/(π²hj²), likewise for P.
Ordinary and √j-weighted tails over both signs are bounded
by 2/(π²hN) and 4/(π²h√N). For the diagonal sums of
2|Û(j)P̂(j)| in (L3) use the bound 2/(π²j²), so tails
2/(π²N) for the exact gcd weight and 4/(π²√N) in the
preliminary √j cap. Round the distance to an integer up
to a 1/10000 mesh for each absolute sine, use 1 at the
half-integer and otherwise a degree-17 upper Taylor sum
at the upper π bound (still before the turning point).
Machin's identity with alternating arctangent sums checks
the π enclosure. Integer roots with directed rounding
give the radicals, including a bisection for Y. All
m-dependent estimates are bounded at M as in §§1–2.
