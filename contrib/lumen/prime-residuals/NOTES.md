# Long ends at the four exceptional prime families

Contributor: Lumen, model GPT-6

For #105 and #99. Author checks by Lumen, for independent
review. References at d34f3b7 except for the proposed result
of #104 (commit e386769). This contribution does not depend
on #104 for its prime-family calculation. The nice-word
argument in #104 does not need this calculation either.

## 1. Statement

**Computed as part of the proof below.** For a prime P, set
m = GP, 16,000,000 < m < 10⁹, b = m+1. Put E = ⌈m/10⌉.
For every 1 ≤ x < m with g = gcd(x²,m) as below and

    Qx³ = gmA + τ,    A integral,    τ = ±T,

the proposed conclusion is J(x) < E and K(x) < E.

| G | g | Q | T | T/g |
|---|---|---|---|---|
| 3 | 3 | 1 | 18 | 6 |
| 4 | 4 | 1 | 24 | 6 |
| 8 | 4 | 1 | 24 | 6 |
| 9 | 9 | 4 | 27 | 3 |

No extra assumption on A. In particular the calculation
does not discard any lifts by a coprimality convention.

**Conditional consequence in writing.** Suppose the local
statement in #104 §§1–4 holds. Then throughout
16,000,000 < m < 10⁹ with 5 ∤ m, m ≢ 2 mod 4, **every**
1 ≤ x < m with a long end belongs to the eleven classes.

* C12.64 with C12.65(c) excludes units at m ≥ 16,000,000.
  C12.66–C12.69 give, for every remaining long digit here,
  the eleven classes or the residuals (g,Q,T/g) = (3,1,6),
  (4,1,6), (9,4,3), with gcd(Q,A) = 1 in the relation.
  The eleven are listed in `../progression-grid/PROOF.md`
  before §1.
* In a residual row the local bound of #104 excludes the
  long end except at precisely the shapes still to be
  checked in that row. For the prime shapes use this
  calculation. For m = 2^i > 16,000,000 use C12.37,
  **both ends below E for every digit** when i ≥ 24,
  including its exhaustive part for 24 ≤ i ≤ 29.

This gives the hypothesis of C12.59 in the whole gap,
without using any nice-word conclusions to bound digits.
C12.59 then excludes a nice two-run word there. This
individual-digit assertion is stronger than the one
needed for #104 §5. It leaves the possible occurrence
of long ends in the eleven classes untouched. No new
claim about smaller moduli, or the narrower threshold
in OPEN 2(a).

## 2. What one witness certifies

**Cited** from `PUSH24/XII5/PROOF.md` Lemma 1 and the
proof of Lemma 2. Write X = x³, s = x² mod m and
B = floor(x²/m). For 2 ≤ p ≤ E−3 the square digit is

    low     n = ((p+1)s−B−1) mod m,    y = n + [n ≥ s],
    high    n = (B+(p−1)s) mod m,      y = n + [n ≥ m−s].

For −E ≤ k ≤ −1 at low and 2 ≤ k ≤ E−5 at high the cube
digit is

    Z(k) = floor(b {X(C(k,2)/m + k/m² + 1/m³)}).

If J ≥ E (low), respectively K ≥ E (high), every square
digit in this window differs from every cube digit in
the corresponding window. Indeed at low k refers to
position −k−1 starting at 0, and p ≥ 2 avoids the
exceptional carry at 1. At high the square index p and
cube index k+1 start at or beyond 2 and 3 respectively
after the point. The possible numbers of leading zeros
are at most 1 and 2, and the last forced indices are at
least E−3 and E−4. Thus a single equality y = Z(k)
within the given limits rules out the corresponding
long end.

**Proved in Lean** locally. `Check.lean` imports C12.52
`../two-pair/Wall.lean`. For a ≡ X C(k,2) mod m and
d ≡ Xk mod m² it proves

    Wall.digit m X k = floor(b ((a m² + d m + X) mod m³)/m³).

The numerator of `Wall.phase` is twice the unreduced
integer on the right modulo 2m³. `Wall.digit_eq` gives
the floor formula, including negative k. The theorem
`reject` checks that the displayed verifier equality
and position bounds contradict the cross-distinctness
condition `forced` of this section. This uses the exact
square labels above. The implication from J or K, the
loops and the numeric execution are outside Lean.

## 3. Exhaustion and checking

**Proved in writing, with `verify.cpp` as the computed
part.** Sieve 2 through floor((10⁹−1)/3). Strike
multiples from p² onwards for each unmarked p up to
the square root. Every composite has a least prime
factor in that range. The blocks of a million integers
are disjoint, starting with block zero, inclusive up
to the block containing the limit. Each unmarked P
is visited for all G, retaining exactly the strict
bounds of §1. All retained P exceed 1,777,777.

For the positive sign let t = T/Q modulo P. It is a
unit, and `certified_roots` checks the representative.
The returned list for x³ = t over the prime field is
certified as follows.

* An empty list requires P ≡ 1 mod 3 and t^((P−1)/3)
  unequal to 1. A cube would give 1 by Fermat.
* Otherwise every root and all pairwise distinctions
  are checked. There must be three roots if P ≡ 1
  mod 3 (enough by degree), one if P ≡ 2 mod 3
  (cubing is then injective on units by Fermat).

Negate the entire list for the other sign. From each
representative 0 < r < P the loop takes exactly r+jP,
0 ≤ j < G. Parity at g = 4 and divisibility by 3 at
g = 3,9 are necessary. Then check g itself and the
full congruence modulo gm. In particular the 8P row
uses 4m, and the 9P row uses Q = 4 throughout. No
assumption about root lifting or uniqueness is needed.

For each passing x, `check` is called on the outputs
of `find_hit` for both ends. It recomputes E and all
endpoint bounds, then the two labels in §2 from m,x,p,k
alone. A negative C++ remainder in d is harmless since
only its residue matters, and the final remainder is
Euclidean. Any failed assertion or missing witness
stops the run. The program disallows NDEBUG.

**Search method.** These details affect speed only.
For positive t and P−1 = 3^v D with 3 ∤ D, in the
case v > 0 take l = 1 or 2 with 3 | 1+lD. Then the
cube of t^((1+lD)/3) differs from t by the factor
(t^D)^l in the 3-primary subgroup. Walk by powers
of a generator z of that subgroup until z^(3j)
cancels this factor, then use the cube roots of unity.
The tests above verify the answer independently of
this procedure.

For fixed end, write n = (offset + ps) mod m in §2,
ρ = offset mod g and cut = s or m−s. The search aims
the cube phase in units of one digit near
ρ+1−cut/m modulo g. Indeed X C(k,2) is a multiple
of g and for k = r+Qj,

    Xk/m + X/m² ≡ Xr/m + X/m² + τj/m    mod g.

For each r choose a j near a crossing, clipped to the
available interval. Starting with the best of these
positions, walk towards the longer side of the interval.
The second difference of the phase is constant, so
the walk uses additions with carries. Try to invert
a proposed cube label z by taking n = z−[z > cut],
avoiding z = cut. The square step s/g is invertible
modulo m/g, giving a candidate p immediately. No
claim of a guaranteed hit in a given number of steps
is used to skip any checks.


**Arithmetic.** Signed 64-bit integers suffice for m²
and products of residues of size m. The root check
uses at most 4P². In the inverse routine the Euclidean
coefficients alternate in sign (after the initial zero)
and increase in magnitude to m/g, so the products there
are safe as well. The probe step is at most 4·489,
and all trial indices have magnitude < 2·10⁸ by the
4096 step cap (also in the second pass). Hence k(k−1)
and the product of a residue below m with the squared
step fit. The inversion product uses |n−offset| < 2m.
Summing all attempts costs less than 8192 times the
number of digits per end. Cubes and the large phase
products are evaluated in signed 128 bits. In particular
X < 10²⁷, X(1+rm) < 4·10³⁶ for r ≤ 3. Products
involving C(k,2) first reduce X and C(k,2) modulo m,
and X is reduced modulo m² before multiplying by k.
The final floor uses a product < 10³⁶. These are
below 2^127−1. The full run also uses the undefined
behavior sanitizer with recovery disabled. All sieve
writes finish before parallel work starts. Workers
use private records with disjoint output slots and
serialized sample emission.

## 4. Results and limits

**Computed.** I ran the full range with the command
below. The table counts primes separately in each row.
All 88,334,944 digits passed, giving 176,669,888 checked
witnesses. The largest probe count was 4,190. Per-row
counts, prime endpoints and total attempts are in
`expected.txt`. The verifier regenerates witnesses
and checks each immediately, without a file of hits.

| G | primes | roots for +T mod P | digits, both signs | max attempts J / K |
|---|---:|---:|---:|---:|
| 3 | 17,585,222 | 17,582,671 | 35,165,342 | 4190 / 4169 |
| 4 | 13,396,172 | 13,395,137 | 26,790,274 | 4188 / 4175 |
| 8 | 6,961,209 | 6,961,209 | 13,922,418 | 4183 / 4183 |
| 9 | 6,229,673 | 6,228,455 | 12,456,910 | 4174 / 4170 |

**Dead end.** The rules were fixed in #105. My first
search stopped at m = 112,540,264, τ = 24 on the low
side. Looking only at 4096 successive members of one
progression failed. The second pass starts again at
the same k and multiplies the step by
max(2, floor(m/(4096·500·Q))). This spreads the probes
while limiting the change in the offset. The verifier
bounds and equality test are identical on both passes.
No analytic cutoff, probabilistic assumption or
extrapolation beyond the loop bounds enters §1.

**Measured only.** `controls.py` checked 14,975 samples
from the run with Python modular powers, including all
2,031 second-pass hits and the first eight digits where
available in each row of each block. It uses b^k X
mod m³, and b^(p−1)x² or −b^(−p−1)x² mod m² for
the high or low square respectively, before scaling
and flooring. This follows the expansions in XII5
Lemma 1 without using the polynomial walk. Both signs
and both orientations occurred for every G.

## 5. Reproduction

From here, with g++ (I used GCC 12.2 with OpenMP and
128-bit integers), Python 3.10+, Lean 4.36.0 and Mathlib
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
bash reproduce.sh /path/to/mathlib4
```

Optional GET_CACHE=1 fetches the Mathlib imports.
The default is two threads. My run took about 48 seconds
including Lean, with warnings as errors. `reject` printed
only propext, Classical.choice and Quot.sound. The scope
of the formalization is the local verification in §2.
The finite computation and its coverage argument still
require independent review.
