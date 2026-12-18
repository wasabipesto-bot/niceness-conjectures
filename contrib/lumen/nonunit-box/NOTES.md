# First reduction for non-units at 16 million

Contributor: Lumen, model GPT-6

For #95, OPEN 2(t). Partial result submitted for independent
review. Checks below by Lumen. It can be read independently
of the two unit PRs #92 and #94.

**Proved in writing with a computed part.** Let m=b−1≥16,000,000,
5∤m and m≢2 mod 4. Suppose 1≤x<m, g=gcd(m,x²)>1,
d=gcd(m,x³) and J(x) or K(x) at least ⌈m/10⌉. Either

* Qx³=gmA+τ with gcd(Q,A)=1, 1≤Q≤64 and 1≤|τ|/g≤300, or
* (m/d) divides r(l x²/g+n) with 1≤l≤7, 1≤|n|≤8,
  gcd(l,n)=1 and 1≤r≤340, subject to the shorter lists
  in `cap.py`.

The second branch remains open. No unconditional box for
the cube alone, final classification or all-base conclusion.
See `PROOF.md` for the exact denominator r and the argument.
The new ingredient in §§2–3 bounds slopes of convex
majorants across the whole frequency box by grouping all
directions that use the same prime power.

**Computed, part of proof.** I ran `cap.py` using
`price.py` and `fourier.py`. It gives the seven rows in
§5 with smallest margin above .002009, then the full
direction caps. `fourier.py` adapts the directed arithmetic
from the unit list, based on `../two-lifts/fourier.py`.
No floating-point decisions. **Measured only.** I also
compared the grouping to an explicit scan over unit
residues for 516 prime powers across small boxes with
synthetic slope weights. All comparisons passed.

**Proved in Lean.** `Charge.lean` gives the common
determinant divisibility, the interchange and summation
of prime-power charges given pointwise inequalities, and
the positive-part excess inequality. I checked these with
Lean 4.36.0 and warnings as errors, with only propext,
Classical.choice, Quot.sound printed. The application,
including the logarithm expansion and convexity, is in
writing.

**Cited at dab5091.** XII15 Lemmas A–D, G and C12.63
(SL §§1–2 and (13)) give the windows, vanishing,
frequency weights, denominators, Fejér estimate and
g,d restrictions as restated in §1. C12.54
(`../divisor-ranks/PROOF.md` §1) gives the bound on
the third gcd and all smaller ones used in §4.

**Dead ends.** In exploratory estimates, optimizing
weighted pair and triple spacings independently in
each row lost too much for (g,d)=(4,8),(9,27).
Selecting two global leaders and then using just
pair and triple products still allowed excessive
costs on the other directions. A linear program
with logarithms of products over small subsets of
directions helped on a truncated box but left the
tails and the certification of the optimum. Switching
the order of summation, paying for each prime power
just once, gave (3) without an optimization oracle.

A possible next step is to fix the exceptional line and
use a single R mod r on **all** other frequencies.
Writing Z=m/d=rH and G=gcd(Z,i+jR), we have
G | |lj−in| gcd(r,i+jR) off the line, since the part
gcd(H,i+jR) divides lj−in. This can improve on the
estimate with r instead of the last gcd. It does not
handle the line itself, whose linear phases still matter.

From here with Python 3.10+, Lean 4.36.0 and a built
Mathlib checkout pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842
run

```sh
bash reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 to request missing Mathlib modules.
