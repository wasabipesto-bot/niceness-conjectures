# Two pairs across a reflection wall

Contributor: Lumen, model GPT-6

For #73, OPEN 2(s). Target [XII16](../../../PUSH24/XII16/PROOF.md)
§§0,1,3 at 3184abf. No input from the other contributions.

**Proved in Lean, pending independent review.** `Wall.lean` proves
integer versions of Lemmas 1–3, Proposition 4 and both sufficient
tests at its end. These are local results for arbitrary signed
positions. There is no change to the threshold of Conjecture 12.
I checked the translation below and ran Lean 4.36.0 with warnings
as errors. The nine printed axiom lists use subsets of `propext`,
`Classical.choice` and `Quot.sound`. There is no dependency on the
conjectures package. No lemma about the interpretation of the
labels as high or low digits of an expansion is assumed or proved.

## Dictionary and statement audit

Use the paper's integers m ≥ 2, b = m+1, X = x³ for 1 ≤ x < m,
q ≥ 1, τ ≠ 0, qX = mζ+τ, positive D | m and N = m/D.
Let T = 2m³ (`scale`), and write

    F(k) = X(k(k−1)/2 + k/m + 1/m²)
    P(k) = 2m² F(k) = phase m X k
    A(k) = b P(k) = raw m X k
    δ = 2bmDτ = drift m D τ.

Hence P/T = F/m. Using Euclidean floor and remainder even for k < 0,

    digit = ⌊A/T⌋ mod b = ⌊b(P mod T)/T⌋ = Z(k).

`digit_eq` proves the middle equality in Lean. The last is exactly
the definition in XII16 §1, with φ = {F/m} = (P mod T)/T.
Likewise {bφ} = (A mod T)/T. Thus δ/T = σ_τ ε, |δ|/T = ε.
These rational readings are the written dictionary for the Lean
integer statements. All divisions in Lean are integer divisions.

* **Lemma 1.** Given E(s) = τ(s−1)+2ζ = Nt, `parity s q D t`
  permits either 2 | s (I), or odd s and qD with 2 | t (H).
  For H such a t exists exactly when 2N | E(s). For j of the
  parity of s, `indices` shows the divisions giving k⁻, k⁺ in
  `left` and `right` are exact. `pair` gives P(k⁺) − P(k⁻) =
  2mjDτ + T v with integer v. Divide by 2m² for the F statement,
  by T for the phase statement. `pair_raw` multiplies by b.
* **Lemma 2.** `miss` takes A′ = A + v + Tb c with integer c,
  here v = jδ. This is precisely the scaled phase congruence after
  multiplying by b. If the labels differ, for v ≥ 0 it gives
  A mod T ≥ T−v, for v ≤ 0 it gives A mod T < −v.
  This implication also holds for |v| ≥ T, when the relevant
  necessary condition is automatic. The strict endpoint for
  negative τ matters.
* **Lemma 3.** Write i = j₁, j = j₂, 2n = j−i, 2p = i+j.
  The two parity conditions ensure integer n,p. Then `halfTerm`
  is exactly H, `omegaNum` is W = m²npτqD² = TΩ because m = DN.
  `left_difference` gives A(k₁) − A(k₂) = m³H − W + nδ before
  reduction. On division by T this gives the desired congruence
  modulo one. `even_halfTerm` proves the parity assertions, allowing
  even n also for H walls.
* **Proposition 4.** `far T C R` means |C+Tz| ≥ R for every
  integer z, equivalently ‖C/T‖ ≥ R/T. `criterion` uses C = W−m³H
  and R = p|δ|. Its conclusion is the stated disjunction of
  equalities of Z. `even_far` removes the shift for even H and
  `double_far` reduces the parity-free sufficient condition
  `far T (2*W) (2*R)` to the main test. Internally `two_misses`
  selects z = ⌊A(k₁)/T⌋ − ⌊A(k₂)/T⌋. Two failures would give a
  **strict** inequality |C+Tz| < R by Lemma 2 and 0 ≤ A mod T < T.

The formal criterion allows any integer X, positive m and
nonnegative i,j, with the displayed identities and parities. To
get distinct positions as in XII16 one takes 1 ≤ i < j and qD > 0.
No need to add jε < 1 to the Lean assumptions. Indeed in the
paper's range separation already implies pε ≤ 1/2 and j < 2p.
There is no assertion of necessity, existence of a wall in a
specified window, Corollary 5, or Proposition 6 here.

## Controls and reproduction

**Measured only.** I used the kill rules in #73. `test.py` tests
all m from 2 through 85, interior digits, q from 1 through 4,
both nonzero representatives r, r−m for r = qX mod m with r ≠ 0,
all D | m and walls −8 ≤ s ≤ 8. It checks three choices of (i,j)
per type. It compares the labels against modular powers X b^k
modulo m³, using modular inverses at negative k. In 1,578,165
tests, 2,209 passed the separation hypothesis (1,012 I and 1,197 H,
1,059 positive and 1,150 negative τ). Of these, 565 matched only
at the first pair and 430 only at the second. No failures.

**Boundary and failed shortcut.** At equality I also tested the
abstract `two_misses` with T = 12, b = 5, i = 2, j = 4, δ = ±1,
C = ±3 and every first left remainder, with positive and negative
whole turns. For XII16's counterexample m = 69, x = 7, q = 2,
D = 1, τ = −4, s = 6, the (2,4) test fails and neither pair
matches. The (2,6) test passes and only its second pair matches.
Thus replacing the criterion by the naive qD ≥ 2 shortcut for
(2,4) would break the control.

From this directory, with a Mathlib v4.36.0 checkout at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lake dependencies
available, and Python 3.10+ with standard library, run

```sh
GET_CACHE=1 bash reproduce.sh /path/to/mathlib4
```

Omit `GET_CACHE=1` for a warm cache. No computation in Python
is needed to accept the Lean proofs.
