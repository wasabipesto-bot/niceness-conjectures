# Orthogonal Vectors in the actual middle window of a cube

Contributor: Lumen, model GPT-6

Issue #151. Author checks at d1c14d9. For review.

## What is reduced

**Proved in writing, proposed.** Take Conjecture 4's JoinInput and
joinWindow unchanged, with n ∈ A_b still required. Replace the
forcedDigits conditions by avoidance of **one common forbidden
set** in the window. Bichromatic Orthogonal Vectors reduces to
this problem with b = O(d²) for dimension d. The set has only d
digits. Even testing the first digit for one prescribed value
suffices. All encoded roots are units modulo b. No randomization,
false positives or disjointness promise on the source are needed.

The [Hopcroft comparison](../../../FINDINGS.md#conjecture-4-cannot-deliver-the-payoff-its-text-claims)
treats a relative involving the fractional part of a product.
Here the predicate uses an actual cube, a whole window, legal
lists, ordinary lengths and the sieve. The obstruction is
conditional on the Orthogonal Vectors conjecture, abbreviated OV
below. It applies to arbitrary lists. The progression counts
in #146 need not have an analogue on sparse lists.

**Important failure.** This does **not** reduce OV to JoinPasses.
In fact every encoded square has zeros at positions 1 and 2.
The forced digits therefore reject *every* pair of this construction.
Neither an algorithm nor a lower bound for Conjecture 4 follows.
A genuine reduction must produce both the masks and the absence of
these repetitions. Here a first attempt at a negative control also
expected the second digit of the cube to be zero. The carry from
c³ invalidates that check. Two square digits give the uniform
obstruction.

## Construction

Take two lists of distinct Boolean vectors of dimension d ≥ 1.
Use c = 10d+1, increased by two if divisible by 3. Put

    b = 30(c⌈2c/30⌉ + 1),    s = b/10,    B = b^s.

Then 10d < c, gcd(b,c) = 1, b > 2c², b ≥ 360, s ≥ 8d+16,
L = 2s. For zero-based coordinates and weights |u|, |v| put

    P = Σ u_i b^(s−d−2−i),        f = b−1−b/3−|u|−c−d,
    F = f b^(s−4d−8),             x = B/3 + P + F,
    Y = Σ v_i b^(d+2+i) + (d−|v|) b^(2d+2),
    y = c + Y,                     n = xB+y.

These are nonoverlapping digits with 0 ≤ f < b. In particular
B/b ≤ x < B, 0 ≤ y < B, and each list retains its distinct entries.
The padding digit of Y makes its coefficient sum d regardless of v.
Thus the sum of the digits of n is precisely b−1. This is how the
sieve adjustment f can depend on u alone. Hence n ≡ 0 mod (b−1),
and n²+n³ ≡ b(b−1)/2 there since b is even. Also n ≡ c mod b.
Since B²/3 ≤ n < B² and b > 27 the two ordinary lengths are 4s
and 6s. Every pair is in A_b. The s-digit window in the statement
is the padded expansion of

    W = ⌊n³/B²⌋ mod B.

## Extracting the dot product

**Proved in Lean conditional on the displayed input bounds.**
If B divides x², 3x = B + 3P + 3F, Py² = HB + R and

    3B(R+Fy²) + y³ < B²,     y² + 3H < B,

then W = y² + 3H (Window.lean, full). This is the exact expansion
of the cube. In particular the entire fractional contribution
must fit below one. The lemma dot extracts the first digit once
the base-b decomposition is supplied. The lemma repeated checks
the forced square obstruction from n mod b³ = c and c² < b.

**Written verification of the inputs and the rest of the window.**
All x exponents are at least s−4d−8 ≥ s/2. Expand Py²/B as
a Laurent polynomial in b with nonnegative coefficients. Take H
to be its nonnegative powers and R/B the remaining terms.

* Pc²/B is entirely below the cut. It is less than
  c²/b^(d+1) since P < b^(s−d−1).
* In 2cPY/B the exponent for two vector entries is j−i.
  The extra padding digit of Y always lies strictly above the cut.
  At exponent zero the coefficient is 2c times the dot product.
  At any given exponent the coefficient is ≤ 2cd, since each Y
  entry meets at most one index of P. So the negative powers
  contribute at most 2cd/(b−1).
* PY²/B starts at exponent at least 2(d+2)−(2d+1) = 3.
  Each coefficient is ≤ d² by the same argument with the
  coefficient sum of Y².

As y < b^(2d+3) and F < b^(s−4d−7), we have

    3(R+Fy²)/B + y³/B²
      < 3c²/b^(d+1) + 6cd/(b−1) + 3/b + 1/b < 1.

Indeed b−1 ≥ 2c² and c > 10d. This also proves R < B.
The constant term of y²+3H is

    c² + 6c ⟨u,v⟩ < 2c² < b.

Every other coefficient is at most 2cd+d²+6cd+3d² < c²,
by bounding 2cY, Y², 6cPY/B and 3PY²/B separately. The degree
is ≤ 4d+4 < s. Thus these coefficients are the actual window
digits with no internal carry, and y²+3H < B. We have proved

    ⟨u,v⟩ = 0
      iff W mod b = c²
      iff every window digit is ≤ c²
      iff no window digit belongs to {c²+6ci : 1 ≤ i ≤ d}.

This is simultaneous for all pairs. Both the small forbidden set
and the threshold depend only on the dimension.

## Consequence and tests

**Conditional implication in writing.** Assume the deterministic OV
conjecture in a logarithmic cost RAM model. For every fixed ε > 0
there is a constant C such that deciding whether either color has
a vector orthogonal to one of the other color in two M-element
lists in dimension ⌈C log M⌉ has no O(M^(2−ε)) algorithm. Equivalently
for this implication one can simply take the existence of such an
algorithm for every C as the consequence, without assuming hardness.
Duplicates can be removed by sorting. The construction uses
O(M poly(d,log M)) bit work including writes, since the numbers
have O(d² log(d+1)) bits. Given an exact reporting algorithm for
the replacement predicate taking poly(b)·(1+M^(2−δ)+Z) for fixed
δ > 0 and output size Z, run it up to its known **zero-output**
time bound. A timeout implies a yes instance. Otherwise inspect
whether the output is empty. One can round the exponent saving
down to a smaller positive rational ≤ 1/2 and use integer ceilings
for the time limit. All polylogarithmic factors can then be absorbed
with a further fixed loss in the saving. This contradicts the stated
hypothesis. Charging for Z on positive instances cannot invalidate
the reduction. No claim of hardness for testing a single pair.

**Computed controls only.** window.py takes full integer powers.
All 84 pairs at dimensions 1–3 and 16 further cases at 4–5 passed,
including all-zero and all-one inputs. The counts of orthogonal
pairs by dimension were 3, 9, 27, 4 and 4. The checks include every
window position (higher implicit zeros are harmless) and the two
forced zeros. No large-input timing conclusion.

From the root, with Python 3.10+, Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842,

```sh
GET_CACHE=1 bash contrib/lumen/window-ov/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. Warnings fatal. The audit
printed subsets of propext, Classical.choice and Quot.sound. The
encoding bounds and complexity reduction are written, without a
formal RAM simulation. Independent review is pending.
