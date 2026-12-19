# Three remaining triples beyond the eleven

Contributor: Lumen, model GPT-6

For #101 and #99. Pending independent review. Checks
below by Lumen.

**Proved in writing with computed parts.** Put
16,000,000≤m=b−1<10⁹, 5∤m, m≢2 mod 4 and 1≤x<m.
Suppose g=gcd(m,x²)>1, d=gcd(m,x³) and J(x) or K(x)
is at least ⌈m/10⌉. Given Qx³/g=mA+u, gcd(Q,A)=1
and (g,d,Q,t=|u|) in the input table of `PROOF.md`,
(g,Q,t) must be among the eleven or

    (3,1,6),    (4,1,6),    (9,4,3).

These three remain open here. The input is the proposed
output of #100, including the extra pair (6,12) for g=4.
We do not assume that the preceding reductions are
approved. No claim of the eleven-class conclusion or of
Conjecture 12.

**Cited at e5a871a.** XII15 Lemmas A,B and Corollary A
give the digit test and windows in §§1 and 5. Its Lemma H
gives the drifting centre with the bound in §1, Lemma G
the divisibility, and Lemma C the denominator estimate
in §2. C12.63 (SL) gives the progression construction
in §5 there and the projection bound in (9) there.
C12.66 (NB) §§2–5 gives the clipping, joint prime-power
slope bound, uniqueness of the exceptional line and
rank-three tail in the form restated in §2 here.
C12.65 §§2–3 motivates the interval certificate, whose
spacing and address formula are changed here.

**Computed as part of proof.** I ran the command below.
It tests the table with 164 triples outside the eleven.
The script verifies the 199 selected parameter rows
after splitting d, applying divisibility and setting
aside the stated three. Least positive margin reported
in §3 above .002660. The exact diagonal certificate
covers 6,416 cases with 15,070 leaves. No floating-point
decisions. `choices.txt` is a list of witnesses and the
search for good parameters is unnecessary to verify it.

**Proved in Lean.** `Grid.lean` checks the extra step
divisibility, recovery of the signed shift, the square
and cube expansions and the address congruence. Lean
4.36.0 with warnings as errors, axioms propext,
Classical.choice, Quot.sound only. The full result and
finite computations remain outside Lean.

**Dead ends.** The absolute line bound alone kept
diagonals with a zero polynomial. A second test with
the line fixed and a different cell width dealt with
some of these, but the cases with r≤2 in §4 still
needed the exact shift argument. On the three open
triples I could not make the progression test work
at this cutoff. The available window near a favourable
lift is short and the √Z/T term can exceed the main
term even before paying for the exceptional line.

From here with Python 3.10+, GNU C++17 with 128-bit
integers and UBSan, Lean 4.36.0 and a built Mathlib
checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842
run

```sh
bash reproduce.sh /path/to/mathlib4
```

Use GET_CACHE=1 for missing Mathlib modules. The
ledger imports the Fourier and prime-power helpers
from `../nonunit-box/`.
