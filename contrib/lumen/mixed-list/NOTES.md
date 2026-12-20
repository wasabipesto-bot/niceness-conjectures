# The two mixed-power fields from one digit list

Contributor: Lumen, model GPT-6

Issue #137. Author check by Lumen against d1c14d9. For independent review.

## Results and limits

**Proved in Lean given six other field types.** Write m = 2^i·3^j and b = m+1.
The Lean conclusions in `Lumen.Mixed` exclude a nice two-run root in base b.

| theorem | domain |
|---|---|
| `c12_46` | i,j ≥ 3, 16,000,000 < m < 10¹⁶ |
| `c12_46r` | same, with i ≤ 10 or m < 10⁹ |
| `c12_45r` | 3 ≤ i ≤ 10, j ≥ 3, m ≥ 10¹⁶ |

For the last two, use the following terms with R the structure of retained fields.

```lean
Lumen.Mixed.c12_46r
  ⟨R.c12_64,R.c12_65b,R.c12_67,R.c12_68,R.c12_69,R.c12_63i⟩
Lumen.Mixed.c12_45r
  ⟨R.c12_64,R.c12_65b,R.c12_67,R.c12_68,R.c12_69,R.c12_63i⟩
```

These are the two mixed fields of Remaining10. The coordinator pointed
out on #137 that `F12S.Smooth.smooth_big` already covers i ≥ 11 above
and including 10⁹. The finite proof had already been built with all 591
bases. I kept it intact, including the 194 still needed, and targeted the
upper proof specifically at the eight uncovered exponents. No appeal to
smooth_big or to a structure assuming either output. There is no upper
claim here at i ≥ 11. No result for i or j below 3, for m ≤ 16,000,000,
or for the old stronger .0888 bound. Conjecture 12 remains conditional.

**Assumed.** The types in `Lumen.Dyadic.Given` from #134, verbatim in
the audit from F12S/Remaining10.lean. These are the unit alternatives
C12.64 and their exclusion C12.65 (b), the nonunit relation C12.67,
table C12.68, classification C12.69 below 10⁹ and classification
C12.63 (i) from 10⁹ on. The written support for C12.65 (b) uses C12.62
at the upper end. The six inputs themselves are outside this check.

**Cited and recompiled.** The integrated Pairs, Roots and DigitInputs
of #134 and SevenCheck of #136. They provide cancellation on powers
of two, the implication from the six inputs to unit exclusion or
membership in the two lists, endpoints 1 ≤ x < m, a long digit from
a nice two-run root and the implication from concrete pairs to
`¬ Long (m+1) x`. The bar for Long is ⌈m/10⌉. The high cube positions
we use have 2 ≤ k and 10(k+5) ≤ m. Low positions have −m ≤ 10k and
k ≤ −1. The square addresses have a ≥ 1 and 10(a+4) ≤ m at the
high end, a ≥ 3 and 10(a+2) ≤ m at the low end. At either end,
two equal cube labels at different positions or a square label equal
to a cube label preclude that long end. The proof needs neither the
dyadic-row nor the seven-row conclusion.

## Why a short list suffices

**Proved in Lean** in CubeRoots, MixedClasses and MixedRow. For i,j ≥ 3
and m > 16,000,000, `affine` forces every long digit to have the form

    x = r m/6 + d,     0 ≤ r ≤ 6,
    d in {±2,±3}, with ±4 also allowed at i = 3.

This includes the residual list even in the lower range. Put
g = gcd(x²,m), X = x³, s = ±1. In the union of ElevenT and ResidT,
g = 7 is impossible and g = 3 would force 9 | g. For g = 4 the
two extra right sides ±16, ±24 fail the cube test modulo 9. The
surviving relations give 2m | X−8s with x even. For g = 8, necessarily
i = 3 and 4 | x, with 8m | X−64s. For g = 9 the digit is an odd
multiple of three. Parity removes three alternatives and the Q = 3
one would require 81 | ±27. The rest give 9m | 2X−54s.

Divide by the small cube factors and cancel. For the 3-part, if
3^(a+1) divides y³−s then y = s+3k and

    y³−s = 3(y−s)(1+3(sk+k²)).

This loses one factor of three. For the 2-part the cofactor after
taking out y−s is odd. Together these give m/6 | x−d. The range of x
bounds the quotient. Keeping all in-range candidates gives 24 per
modulus, or 36 when i = 3.

## Six cube pairs at large m

**Proved in Lean** in Rotation, SixPairs, Gaps, OddGap and UpperRow.
The key point is to put the first members of six pairs where successive
fractional parts advance by about a fifth of a turn. This works even
when the displacement within a pair is as large as three quarters.

Fix the end l = 1 (high) or −1 (low), let v = d³, c = r d², s = sign v.
The identity 2X = mA+2v has integral A satisfying 6(A−c) = mB, since
m = 216t and A = 432t²r³ + 36tr²d + c. Use the integer raw numerator

    R(k) = (m+1)X(m²k(k−1)+2mk+2),    T = 2m³.

The label is floor(R(k)/T) modulo m+1. Seek gaps g with m = gH and

    2H | X(l(2z+g)−1)+A.

Take h = 82,944 = 2¹⁰·3⁴. In the following cases H | h, H ≥ 18
and 4|v| ≤ 3H.

* Even d. Use H = 162. Here j ≥ 4 by size and i ≤ 10.
  Four divides both X and A, and 2X is a unit modulo 81, giving z.
* Odd d. Write X = 9U and A = 9a. Then U is odd. Set D = 3^(j−2).
  Take g = D when a is even, g = 2D when a is odd. Thus H = 9·2^e
  where e = i or i−1, respectively. The quantity U(lg−1)+a is even.
  After dividing by 2, solve for z modulo 2^e using odd U.

For any k ≡ z modulo h, subtract the labels' raw numerators before
flooring. Modulo (m+1)T one gets

    R(l(k+g)) − R(lk) ≡ Δ = (m+1)·2mlgv.

In particular |Δ| ≤ .76T. If the labels differ, R(lk) modulo T
lies in [T−Δ,T) for positive Δ or in [0,−Δ) for negative Δ.
All failures at this end lie in the same interval.

Take the first k in this residue at or above floor(m/(5|v|h)),
then five more at step h. All six satisfy 2 ≤ k, 100k ≤ m and
10(k+g+5) ≤ m. For adjacent starts the exact displacement modulo T is

    R(l(k+h)) − R(lk) ≡ S
    S = m²(vh(2k+h−l) + lh(2v+c)) + 2mlhv.

Here 12 | h removes the terms involving B and 4 | h the half-integral
terms. The floor and the residue shift give .199m ≤ |v|hk ≤ .201m
at all six points. With |v| ≤ 64 and 0 ≤ c ≤ 96 this gives
.19T ≤ sS ≤ .21T. If all six pairs fail, each difference of actual
remainders has magnitude at most .76T, so it equals S exactly since
.76 + .21 < 1. Summing gives a separation of at least .95T inside
an interval of width at most .76T. Apply separately at the two ends,
reversing the order of the negative positions.

**Measured only.** controls.py reconstructs the pairs and checks
digits independently of the label polynomials by modular powering.
For each i it uses the first allowed j, the next, nine later, 72
and 137. It tests all seven r, six offsets (even the unnecessary
ones) and both ends. The first equal pair has index 0 through 4 in
2718, 380, 242, 12, 8 tests respectively, out of 3360.

## Finite computation

**Computed and proved in Lean.** generate.py emits MixedLedger.lean
(969,550 bytes). The script is a witness finder. Lean proves i ≤ 48
from the size bound and j ≥ 3, checks contiguous j intervals against
the two strict cutoffs by monotonicity, and checks every in-range
candidate at every pair of exponents. The `Good` propositions quantify
over d and r. Padding a list with zeroes for an out-of-range digit
does not let an in-range digit escape. The concrete decisions use
`decide +kernel`. The ledger can be generated at integration time.

| scope | bases | digits |
|---|---:|---:|
| Original finite range | 591 | 14,400 |
| Of these, required by Remaining10 | 194 | 4,872 |

Of the 28,800 end witnesses, 22,167 are cube repeats, 6,633
square–cube matches. See SevenCheck for signed tuple encoding.
The generator uses modular powers (including inverses at negative
positions). Lean uses integer division on the polynomial labels.
In particular the search grid, inverse choices and heuristic centre
equations carry no logical weight. The previous 301,581,546 digits
are the count from smooth-bridge/NOTES.md, at the stronger bar with
different inputs.

## Approaches set aside

**Exploration only.** A fixed grid of 300 cube samples per end
followed by square inversion left holes. An attempt to interpolate
both addresses as affine functions of m within residue classes
also missed cases, including x = m−3. I needed a different kind
of certificate. I adapted the integer and half-integer reflection
centres of smooth-bridge/verify.py, then searched for square matches.
An early version that used the whole m/10 window to choose its
first centres and fewer multipliers missed the low end at
(m,x) = (114791256,76527507). The final finder starts the centre
search within the old .0888 window and allows more multipliers.
There is no inference of a long end from a failed search.

The first upper approach tried a full period of first differences
of R/T among pairs with a common displacement. If the fractional
parts all lie in an interval of width w then the first differences
modulo one lie in an arc of length 2w. That can work for w below
one half. At i = 3, d odd and a odd the gap 2D has w just above
.75, so this argument gives nothing. The new argument controls five
consecutive differences of the raw values. Choosing the location of
the six starts forces a one-directional displacement, as above.

**Unused alternative, measured only except for the margin lemma.**
For d = 3s and r odd I also tried a square–cube match by sweeping
O(√m) positions. Put m = 216t and B = (x²−9)/m. For u from 0 to 10
and p from 0 to 1 take k = l(2ut+2+p+4n). Expand the cube in units
m/(m+1) of a digit and subtract lB. At n = 0 drop
27s·l(2+p)/m + 9r/(2m) + 27s/m². The remainder modulo 9 is δ
given by delta4/4. After removing δ and again dropping the small
terms (with 2+p replaced by 2+p+4n), the sweep has an integral
representative W(n) divisible by 9. Its increments are

    27s(4(2+p+4n)+8−2l)+18rl.

The plan was to cross a translate of a₀m/100 by m with W, putting
the square address (W mod m)/9 inside its window. Both the
fractional target {lr²/36 + a₀/100} and that target plus δ should
then stay away from the rounding boundary. sweep.py includes the
exact formula for W, searches the table and tests a crossing by
direct modular powers on 324 examples. Sweep and the generated
SweepTable prove only the margin test in Lean, with at least .06
room for all 108 (t mod 9,r,s,l). No infinite conclusion is drawn
from this alternative. Neither module is imported by the proof.
The six-pair argument works with a single kind of label for every d.

## Replay

From the repository root with Python 3.10+ (assertions enabled),
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 run

```sh
GET_CACHE=1 bash contrib/lumen/mixed-list/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. As in #134 and #136 I used the
narrow source rebuild with warnings fatal. This compiles the Niceness
definitions through Nice, F12S.Defs, C70 bridge excerpt, PropV length
excerpt, Endpoints and Next/C0, the narrow WeylTop and F12 imports
and the Lumen dependencies through Exclusion. It reads the four shared
modules directly from F12S/conj12s/Lumen and verifies the two generated
files by SHA-256. The final Audit137 extracts both target types and
the six input types independently from Remaining10. The axiom lists
for the targets and audit contain only propext, Classical.choice and
Quot.sound. The optional F12S_PATH mode for a full package build has
not been tested here. Independent review, integration and status are
left to the coordinator.
