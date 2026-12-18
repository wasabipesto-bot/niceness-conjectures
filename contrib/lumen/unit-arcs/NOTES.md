# A table-free collision for unit digits near a rational

Contributor: Lumen, model GPT-6

Proposal for #83, OPEN 2(t). All author checks by Lumen.
XIIk refers to `PUSH24/XIIk/PROOF.md` on 5745553. Submitted
for independent review.

## Theorem and use

**Proved in writing with local Lean proofs.** Suppose

    h ≥ 2,    m = b−1 = hN ≥ 2048(h²+2)²,
    1 ≤ a < h,    gcd(a,h) = 1,    Z ∈ {1,−1},
    x = Z+aN,      gcd(x,m) = 1.

Then J(x) and K(x) are both below ⌈m/10⌉. At either end
there is a square–cube collision with cube index of absolute
value at most √(2m)+3h²+1. The denominator can always be
reduced first by replacing (a,h,N) by (a/d,h/d,dN) with
d = gcd(a,h).

This replaces the table and size condition in XII15
Proposition 6. For h = 2,3,9 the largest required m is
14,108,672. Thus these shapes are excluded throughout
the gap in C12.59. Every h ≤ 128 works from
549,890,039,808 and every h ≤ 257 from 9·10¹².

**Diagonal application, proved in writing.** Let x be a unit
digit with Q(x³−Z) ≡ 0 mod m. If m | rQ²(x²−1), put
D = gcd(m,rQ²). Modulo m/D we have x³ ≡ Z and x² ≡ 1,
so x ≡ Z. Hence h = m/gcd(m,x−Z) divides D. For h = 1
use XII15 Lemma T (digits 1 and m−1 have no long end for
m ≥ 71). Otherwise x has the stated form when m meets
the size condition, by 0 < x < m and N > 2. This applies
in particular to the unit direction (1,−1) of C12.54
when |τ| = Q. Indeed r is then the denominator of
Q²(1−R)X/m, where R inverts x² and X = x³. Multiplying
through by x² and cancelling X gives the required
divisibility. Any upper bound on D or even rQ² suffices
in the size test.

For example in the setting of `../divisor-ranks/PROOF.md`
§3 at 9·10¹² even the loose caps r ≤ 10,7,5 for Q = 1,2,3
respectively suffice, with rQ² ≤ 45. This avoids all
three sharp small-denominator exclusions including Q = 1,
r = 5. The earlier referee correction on #76 gives 6 for
the second cap, so 7 here is just an upper bound. No
new bound on the first pass or on all unit digits is
assumed or concluded.

## 1. Square addresses

Use ε = 1 for high and −1 for low. Write W = h²,
C(k) = k(k−1)/2 and set

    F(k) = X(C(k)+k/m+1/m²),     z′(k) = {F(k)/m + εs/m},
    x² = mB+s,  0 ≤ s < m,      R s ≡ 1 mod m.

**Cited.** XII15 Lemmas A and B at g = 1 give the following
test. Let E = ⌈m/10⌉. For an integer k in [2,E−5] at high,
[−E,−1] at low, take any integer j and write
F(k)−εx²/m = j+t. If

    1/b ≤ z′ < 1−1/b,      0 ≤ z′+t < 1,
    {Rj/m} ∈ [7/m, 1/10−7/m],

then the cube at k equals the square at address Rj modulo
m in the forced window. Indeed the last interval is
interior to the address arc in Lemma B(d). This contradicts
an end of length at least E.

Here are the algebraic identities needed from the method
of XII15 Lemma U, verified for general h. Put

    c = (2Za+a²N) mod h,        s = 1+cN,   B = (2Za+a²N−c)/h,
    ψ = 3Za²+a³N,              e = 3a+Nψ,   X = Z+Ne.
    u ≡ −c s⁻¹ mod h,         R = 1+uN.

The representative u can be taken even. For odd h add
h if necessary. For even h, a is odd, x is odd, N is
even, hence so is c. The formula for s is in range
since N > 1, and Rs ≡ 1 mod m by the choice of u.
Crucially,

    uX ≡ −cx ≡ a−e mod h,                                    (1)

since (2Za+a²N)x = e−a.

For any k let

    P = ψ−εch,            Ψ(k) = P+hek,
    τ(k) = {Ψ(k)/W},     J₀(k) = X C(k)−εB+⌊Ψ(k)/W⌋,
    σ(k) = (Zk+3a/h−ε)/m + Z/m².

Expansion gives F(k)−εx²/m = J₀(k)+τ(k)+σ(k). In
particular X/m² = Z/m² + 3a/(hm) + ψ/W. For i = 0,1
take j = J₀(k)+i and t = τ(k)−i+σ(k). Define starts

    Aᵢ(k) = ε(ch+a²)/W − uj/h   mod 1.

We have

    Rj/m ≡ z′−Aᵢ(k)−δ mod 1,
    δ = (t+ε(1+2aZ/h))/m + ε/m².                              (2)

Indeed j/m = F(k)/m−εx²/m²−t/m, and Rj/m adds uj/h.
Thus when |t| < 1 the correction has |δ| < 5/m.

## 2. The interval argument

Write L(k) = 1−τ(k). On the circle take the arc of length
1/10 beginning at Aᵢ(k). Intersect it, in coordinates
[0,1], with [0,L(k)] for i = 0 and [L(k),1] for i = 1.

**Selection lemma.** Some k and i give a single closed
interval of length at least 1/30 in that intersection.
Endpoints will be removed in §3.

* If h ∤ eu, take k = hn. The cut L is fixed, and
  J₀(hn)−J₀(0) = X C(hn)+en. Since u is even, h divides
  u C(hn). Hence either start moves by −ue/h per step.
  Choose the longer side of the cut, with its associated
  i. The midpoints of its arcs form a translated subgroup
  of order at least two, so one lies on that side, whose
  length is at least 1/2. From that midpoint at least
  1/20 is available on one side, as required.
* If h | eu, put v = eu/h. Choose k by
  ak ≡ 1−X C(u)−v mod h. The cuts at k and k+u agree.
  Moreover

      J₀(k+u)−J₀(k) = X(ku+C(u))+v.

  Multiplying by u and using (1) and h | eu gives
  u(J₀(k+u)−J₀(k)) ≡ u mod h. Hence A₀(k+u) = A₁(k)
  on the circle. The very same arc is available on both
  sides of the cut. Splitting it at zero and at the cut
  gives at most three pieces with total length 1/10.

This also handles τ = 0. The second side then has length
zero, so the chosen piece necessarily uses i = 0.

**Lean.** In `Arcs.lean` take z,w with az = 1+hw and j
certifying (1) in `select`. Set A there equal to
60ε(ch+a²)+60huεB. In units 1/(60W), `loc` is the start,
`cut` the cut and `fits_iff` interprets `fits` as the
existence of a closed subinterval of length 2W. The
variable bit in `loc` is i above. The two cases are proved
with `orbit` (by Euclidean division) and `shared`.
No finite enumeration enters this argument.

## 3. Sweeping the interval with step h²

Both the cut and the starts are fixed on k+Wℤ. For
d = Wl the change in Ψ/W is ehl, and h divides both d
and C(d). In the latter assertion h·l·(h²l−1) is even.
In addition,

    F(k+d)/m − F(k)/m
      ≡ [Z(dk+C(d)) + 3ahl + Zd/m]/m    mod 1.                 (3)

Indeed X/m = Z/m+e/h, so the binomial term loses the
integer e(dk+C(d))/h, and the linear term loses ψl by
e = 3a+Nψ. `period` proves the simultaneous congruences
in Lean. Its phase is 2m³ times F(k)/m. The congruences
hold for either sign of l.

Choose the representative k₀ of the selected class in
[2,W+1] at high or [−W,−1] at low. Put

    kλ = k₀ + εWλ,     0 ≤ λ ≤ n = ⌈√(2m)/W⌉+1,
    K* = √(2m)+3W+1.

All |kλ| ≤ K*. By (3), z′ moves by Z times the following
distance, modulo one, from its initial point. Set
κ = Wk₀+C(W)+3ahZ+W/m. The distance is

    [W² C(λ)+λκ]/m          high,
    [W² λ(λ+1)/2−λκ]/m     low.

At high, 0 < κ < 2W²+1. At low, −W² < κ < W². Indeed
3ah ≤ 3h(h−1) ≤ C(W) for h ≥ 2. At the upper high
endpoint W(W+1)+2C(W) = 2W², hence the allowance of
one in the strict bound. So the distance increases from
zero to at least W² C(n)/m ≥ 1 with each step at most

    η = W²(n+2)/m ≤ (W√(2m)+4W²)/m.

On the low side the bound follows from λ ≤ n−1 in a
step beginning at λ. In either direction any closed
interval of length at least η is hit by a sample point.

Shorten the interval of §2 by (K*+12)/m at both ends.
It still has length greater than η since

    η+2(K*+12)/m
      ≤ (W+2)√(2/m)+(4W²+6W+26)/m
      ≤ 1/32+4/2048 < 1/30.

Here 4W²+6W+26 ≤ 4(W+2)² and m ≥ 2048(W+2)².
In particular K*+5 < m/10, giving the cube window.
At the hit, z′ is separated from 0 and 1 by at least
(K*+12)/m. For the chosen i, both z′+τ−i and z′−Aᵢ
(the latter taken modulo one) are at least this far
from the endpoints of [0,1] and [0,1/10] respectively.
Since |σ(kλ)| < (K*+5)/m, we have 0 < z′+t < 1,
in particular |t| < 1. Equation (2) now places the
address inside [7/m,1/10−7/m]. This proves the collision
by §1. No nonzero lower bound on τ was needed.

## Scope, checks and reproduction

The initial rule and controls were fixed on #83. The old
step 2h² and guaranteed length 1/40 do not give this
placement at h = 9 and m near 16 million. Even the term
162√(2/m) alone exceeds 1/40. Using step h in (3) can
leave a nonintegral phase term ψ/h and the start can
change by −ue/h. This is useful for selection and unsafe
for sweeping. I first explored extended tables of best
components. The argument in §2 removes that dependency
and the two cases do not require finding an optimal arc.

**Proved in Lean** are the local selection and simultaneous
period statements above. I checked them with Lean 4.36.0
and warnings as errors. They print only propext,
Classical.choice and Quot.sound (a subset for `fits_iff`).
The algebra giving the inputs, the sweep estimates and
the digit application are in writing. **Cited** are XII15
Lemmas A, B and T as stated above. No reliance on its
Proposition 6 or on a classification outside its range.

**Measured only.** `test.py` constructs witnesses near the
new lower boundary, including an actual representative of
each of the 17,656 original residue classes (reducing
a/h before applying the theorem), and larger denominators
up to 10⁸. It locates a hit by integer bisection on the
sweep, then checks the actual cube and square labels by
modular powers and checks the forced windows. It uses
⌊K*⌋ for testing placement at integer k. I got 28,296
matches, with 9,170 shared arcs, 19,126 nonconstant
orbits, 2,215 degenerate cases and 12,750 uses of i = 1.
The samples are not proof inputs.

From here with Python 3.10+, Lean 4.36.0 and a built
Mathlib checkout at the repository pin
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 to request missing Mathlib modules.
