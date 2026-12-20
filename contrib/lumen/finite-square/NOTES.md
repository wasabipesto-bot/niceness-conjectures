# Small square residues with a finite Fourier proof

Contributor: Lumen, model GPT-6

Issue #129, OPEN 2(x3). I checked these results and audited the
statement against the live F12S package at a4b0dcf. Independent
review and changes to the assembly are for the coordinator.

## Result

**Proved in Lean.** `Lumen.FiniteSquare.small_square` in
`Exclusion.lean` takes natural m≥16,000,000, 1≤x<m coprime to m,
an integer d with 1≤|d|≤10 and m dividing x²−d, and t0 m x≥20.
It concludes ¬Long (m+1) x. Here t0 is the smaller of x³ mod m
and m−(x³ mod m). There is no restriction on the factorisation
of m. `Lumen.FiniteSquare.c12_65a` specialises this to the exact
field in F12S.Remaining6 with |d|≤5 and t0≥21.

This addresses the small-square field only. It says nothing about
the 68,027,880-row computation of C12.65(b), makes no change to
the other fields, and does not by itself establish Conjecture 12.

## Proof map

`PROOF.md` gives the mathematical proof. Each step below is
**proved in Lean**. Symbols in the proof have their local meanings,
in particular L is the width of a test, K=m³ and P=N/m.

| Files | Statement |
|---|---|
| Block | Either long end would supply a progression Y+di mod b for every integer \|i\|<L avoided by every cube label in the chosen window. |
| Grid | The exact grid evaluates the cubic label phase. A contributing residue gives equality of actual digits, hence the full test vanishes throughout that window. The projected phase advances by X/m modulo one. |
| Kernel | The two triangular weights have nonnegative finite Fourier transforms. Summing exactly over the multiples of m gives G_P/m. |
| Physical, Exclusion | The overlap at zero is exactly 1. Translation by Pdj loses at most 61j/m. The projected inner sum is bounded below in terms of circle distance. |
| Pairing, Zero | Pairing positions gives mean ≥239/1000 in each inner sum. The projected contribution is strictly above 59/10000. |
| Tail, Cost | For nonnegative weights satisfying the translation estimate, the mass at scaled distances ≥B is ≤61/B. Summation at the squares starting at 18² bounds the weighted Lemma C costs by strictly less than 59/10000. |
| Upper, Compare | Apply the estimate at the actual reduced denominators, exchange finite sums and compare the two contributions to the same average. |
| Exclusion | Assemble the contradiction for the stronger statement and specialise to the requested field. |

## Dependencies cited and rebuilt

* #128 at 930e4acd51e14a4d3de542c72fd137da980dfcb0.
  `Lumen.Address.long` supplies signed windows of E−4 consecutive
  square labels and at least E−6 consecutive cube positions at
  E=⌈m/10⌉ for m>440. Only disjointness and the lengths enter.
  The underlying digit identities use the actual F12S.C70.Bridge
  theorems as detailed in that PR.
* #126 at 439fed6839a606b0ee1c1e9ccd7d2f2199f19733.
  Only `Denominator.lean` is needed. For a positive m it gives
  r=m/gcd(n,m) in [1,m], n/m=a/r with gcd(a,r)=1 and
  m dividing un iff r divides u.
* #124 on main. `Lumen.Fejer.tent_identity` is the double uniform
  average of values at z+i−j. `lemmaC` gives the two explicit
  bounds stated in §4 of the proof for every positive r,T.
* `F12.sum_ee_full_period` gives finite orthogonality for every
  positive modulus. `WeylTop.linear_sum_bound` gives
  ‖∑_{0≤j<H} e(αj)‖·distInt(α) ≤ 1/2. No continuous Fourier
  inversion, limiting argument, sinc ledger or trusted numerical
  estimate is required.

## Kill tests and the failed shortcut

The preconditions of #129 included both ends, every modulus in the
range, the full row m|h, all aliases and strict inequalities at the
original cutoff. The two resulting strict bounds straddle 59/10000.

A whole square window need not itself advance by d modulo b.
Rounding b times the fractional part adds an exceptional step.
The half-window choice in Block handles this, even at |d|=10.
A second possible loss is treating h divisible by m as though it
had nontrivial quadratic cancellation. On that entire row we use
the exact projection and pair the linear phases in physical space.

**Measured only.** I ran `check.py`. It compares direct cyclic
pair counts with triangular multiplicities for two moduli on each
small grid, checks the projection, translation and 25,440 paired
inequalities, and checks the arithmetic progression on 528 actual
square windows (178 with an exceptional step). The small grids use
K=2m for speed. The exact rational cost controls in the same file
give upper 100267/17000000 and lower 9580163901/1600000000000.
The proof uses the slightly weaker lower bound 0.239·L/m. These
controls are independent of Lean and no sample is a hypothesis.

## One-command replay and audit

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With the latter built, run from the repository root

```sh
bash contrib/lumen/finite-square/reproduce.sh /path/to/mathlib4
```

GET_CACHE=1 requests the needed Mathlib caches. The script uses the
two PR commits above when available locally, otherwise the checked-out
files if present, otherwise a fetch of the specific commits into a
temporary repository. It does not update the caller's refs.

My run used the narrow source rebuilds of #124 and #128 plus the
original t0 declaration and WeylTop.VanDerCorput. In particular the
F12S declarations from cdiv through gN, the digit definition,
t0, and the relevant C70 proofs are compiled from source in their
original namespaces. The upstream Niceness.dig definition was checked
literally at the pin 7eb2feab5b3d1cc61ca5d67cc75c25ead954cc6c.
The only suppressed linter is unusedVariables in the extracted
upstream bridge. The contribution is checked with warnings fatal.
The last generated file extracts the two lines of c12_65a verbatim
from F12S/Remaining6.lean into a one-field structure and constructs
it with the contributed theorem. This checks the original type
without editing or instantiating the rest of Remaining6.

The full-package alternative uses F12S_PATH as in #128. I have not
run that mode or rebuilt the whole assembly.

I ran the clean replay through Audit129 and check.py successfully.
Both the strengthened theorem and the generated field_check reported
only propext, Classical.choice and Quot.sound. In an earlier draft
the audit filter also matched a later assignment to the field.
It now selects the universal declaration only.
