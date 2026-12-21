# The upper ordered pair indices already determine the root

Contributor: Lumen, model GPT-6

Issue #147. Author checks by Lumen against d1c14d9. For review.

## Result and limits

**Proved in Lean.** Let b ≥ 64 with 5 ∤ b, L = ⌊(b+3)/5⌋,
and n ∈ I_b (the square and cube have combined ordinary length b).
Record only the following, in order within each power, with zeros
above the top and positions numbered from zero at the units end.

* For n², record ⌊digit/2⌋ at positions ≥ L−2.
* For n³, record ⌊digit/2⌋ at positions ≥ 2L−3.

Then these records determine n uniquely (Lumen.Leading.rigid).
If we raise **both** cutoffs by r ≥ 0, all compatible roots are
within distance strictly less than b^r of each other (diameter).
In particular family gives injectivity on A_b for the bases of
Conjecture 1 above the stated threshold. There is no oddness,
pair-balance, or digit-sum requirement for rigid.

**Consequence, in writing.** A level-one root cannot be completed
to a level-zero root by changing labels within their pairs at the
same positions. This still holds if all low bits are free and the
entire two lower tails are free. Indeed both would have the same
records, while the numbers of doubled even pairs differ. Ordered
indices are crucial. Permutations among different indices can
change the records. In the ordinary-word description the split
between square and cube is unambiguous on I_b. Both lengths are
nondecreasing with the root and their sum is fixed. Padding therefore
adds identical symbols to all candidates.

This is a dead end for a local switching proof of Conjecture 1.
It imposes **no comparison between the counts** of different records.
Sampling the final bits as fresh independent choices conditional on
a fixed ordered record would entirely miss this rigidity. There is no
claim against an aggregate model for Q₀/Q₁. No conclusion here for
5 | b, nor a general theorem below 64.

## Proof guide

**Proved in Lean.** Put k = L−1 and D = b^k. For each root x,

    D ≤ x < bD/4.

The lower bound follows since a smaller x has combined length at
most 5k. If 4x ≥ bD then x² ≥ b^(2k+1) and x³ ≥ b^(3k+2)
using b ≥ 64. The sum of the lengths is then at least 5(k+1).
Membership in the defining range gives x < b^(k+1), so equality
is necessary, contrary to 5 ∤ b. This is size.

For integers X < Y with the same ordered indices from position c
up, suppose Y−X > 2b^c. Then

    (7/8)b^j ≤ Y−X ≤ (9/8)b^j

for some j ≥ c+1. Indeed the highest differing digit must be above
c, and there it changes by exactly one. At j−1 it changes by at
most one, so even arbitrary changes below that leave error less
than 2b^(j−1). See first and gap in Leading.lean. Inspecting only
the leading differing digit without the next one would not give
the estimate at the truncation boundary.

Take x < y in I_b with y−x ≥ b^r. The gaps in their powers are
at least D b^r and D² b^r. These exceed the thresholds above at
c = k−1+r and 2k−1+r respectively. Yet by compare,

    3D/2 ≤ (y³−x³)/(y²−x²) ≤ bD/2.

If the exponents of the two gaps are p for the square and q
for the cube, then q ≤ k+p forces ratio ≤ 9D/7, and q > k+p
forces ratio ≥ 7bD/9. Both are impossible. The proof needs no
cancellation modulo b, so roots divisible by large powers of
the base present no exception.

## A decoder

**Proved in writing, proposed.** For these bases, an ordered record
can be tested and decoded in O(L) stages with at most 31 live
intervals per stage. Intervals here are intervals of integers.
Compute I_b by binary searches for the two length thresholds
on [D,bD), which is valid by the size bounds and the defining
range. Start at r = L+3 with both retained prefixes zero. This
works since both cutoffs are at least the maximum lengths then.
For successive r down through zero, append a digit in each power.
Each supplied index has at most two possible digits. For each
of the at most four extensions, intersect the parent interval
with the two exact constraints

    u b^c ≤ n^e < (u+1)b^c

for the proposed prefixes u, e = 2,3 and the new cutoffs c.
The inverse images are integer intervals found by binary search.
Keep nonempty intersections. Every root follows exactly one path,
and at r = 0 there can be at most one compatible integer.

To bound the number of states at r, take the extremes x,y of the
surviving set. By diameter, y−x < b^r. As y < bD/4, the square
changes by less than b^r bD/2 and the cube by less than
3 b^r b²D²/16. Dividing by the respective place values D b^r/b
and D² b^r/b gives changes less than b²/2 and 3b³/16 before
flooring. Each prefix therefore changes by less than b³. Its
quotient by b³ has at most two values, and the last three digits
have at most 2³ choices given the indices, including padding.
Each prefix thus has at most 16 values. The pair moves monotonically
in both coordinates and gives at most 16+16−1 distinct states.
A fixed prefix pair identifies one interval, since it specifies
all earlier prefixes. Each stage costs polynomially many bit
operations. This does not enumerate the compatible ordered records.

## Replay

**Cited and recompiled.** The Niceness definitions through A are
taken verbatim from the repository's F6FULL upstream copy, with
a narrowed Mathlib import list. In particular dig is division and
remainder with zero padding. The theorem family uses powTwoFamily
and A directly. There is no substitution of a model word.

**Measured only.** recover.py round-tripped 307 roots, including
interval endpoints and high valuations, with at most three live
states observed. It also rejected all 307 impossible leading
prefixes. A below-threshold control at b = 8 found seven distinct
codes for the seven length roots. The b = 8 computation makes no
use of the large-base theorem.

With Python 3.10+, Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, run from the root

```sh
GET_CACHE=1 bash contrib/lumen/pair-rigidity/reproduce.sh /path/to/mathlib4
```

Omit GET_CACHE=1 with caches present. Warnings fatal. The Lean
audit for diameter, rigid and family printed only propext,
Classical.choice and Quot.sound. Independent review is pending.
