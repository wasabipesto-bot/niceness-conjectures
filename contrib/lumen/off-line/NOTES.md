# The exceptional line and the off-line estimate in XII15

Contributor: Lumen, model GPT-6

Issue #125, OPEN 2(x1). I checked the statements against
`PUSH24/XII15/PROOF.md` §4 at a4b0dcf and replayed the Lean proofs below.
This is an author audit. The coordinator handles independent review.

## Statements and audit

Use the namespace `Lumen.Projection`. Take positive natural m, Q, integer
x, R and v = (l,n) in ℤ². Set X = x³, g = gcd(x²,m), d = gcd(X,m),
N(v) = Q²(l+nR)X, r(v) = m/gcd(N(v),m). The norm |v| is Euclidean.

* **Proved in Lean**, `Denominator.lean`. The denominator `den` is r(v).
  `reduce` and `reduced_phase` give an actual coprime presentation of
  N(v)/m with that denominator, including when the phase is integral.
  `red_dvd` gives the equivalence between clearing a phase and divisibility
  by its reduced denominator. In `det_dvd`, clear both phases, multiply by
  the opposite second coordinate and denominator, and subtract. This gives
  (m/d) | r(v) r(w) Q² det(v,w), also for dependent v,w.
* **Proved in Lean**, Lemma D(i–ii). In `Line.lean`, `hadamard` and
  `determinant` give m ≤ d cost(v) cost(w) when det(v,w) ≠ 0,
  with cost(v) = r(v) Q |v|. In `Denominator.lean`, `haxis` gives
  m ≤ d Q² |l| r(l,0) for l ≠ 0 and `vaxis` gives
  m ≤ g² Q² |n| r(0,n) for n ≠ 0. The latter uses R x² ≡ g mod m,
  precisely the address congruence since x² ≡ s mod m. No coprimality
  of m with Q is needed.
* **Proved in Lean**, D(iii). `Small` excludes zero and tests
  cost(v) < √(m/d). See `small_iff` for the quotient form. The strict
  inequality contradicts the determinant bound for independent small
  vectors. `collinear` and `exists_line` select a common line.
  Under the address congruence, Q² d ≤ m and Q² g⁴ ≤ m d,
  `off_axes` excludes both axes and `exists_non_axis` gives a direction
  with both coordinates nonzero. These are exactly the two parts of
  m ≥ Q² max(d,g⁴/d). When no vector is small the proof chooses (1,1).
* **Proved in Lean**, D(iv). For nonzero v outside the small set,
  `non_small` gives 1/√r(v) ≤ A √|v| with A = √Q √√(d/m).
  Dropping v ≠ 0 would give 1 ≤ 0 at the origin.
* **Cited and rebuilt**, PR #124, `Lumen.Fejer.lemmaC` and `rho_le`.
  For positive T,r, any integer centre z, and phase
  θ i(i−1)/2 + β i + γ with θ ≡ a/r mod 1 and gcd(a,r) = 1, the
  normalised tent average of its exponential has norm at most
  ϱ_T(r) ≤ 1/√r + √r/T. This includes even and composite r.
* **Proved in Lean**, `Corollary.lean`. Take positive natural T and
  any integer centre. Each nonzero mode has real parameters θ,β,γ,
  with θ = N(v)/m plus an integer. Supply a direction whose determinant
  with every small vector vanishes. The term `offTerm` is zero on its
  line and elsewhere equals the coefficient times the tent average.
  `pointwise` applies D(iv) and Lemma C with r(v) ≤ m.
  `finite_bound` works for any finite subset S of modes. The norm of
  the sum is at most

      A ∑_{v∈S} |c(v)| √|v| + (√m/T) ∑_{v∈S} |c(v)|.

  `corollaryD` proves summability of the complex terms and this bound
  over all nonzero modes when both nonnegative sums converge. The line
  hypothesis alone suffices for the estimate. A genuine nonzero
  direction is supplied by either existence theorem above.

## Limits and kill tests

The rules in #125 required the reduced phase itself, both axes, the
strict cutoff, a nonzero domain for D(iv), and a separate series proof.
All passed. A pitfall in transcribing Corollary D is that absolute
summability alone allows an infinite weighted right side. For example,
put c(n,0) = n^(−3/2) for n ≥ 1 and zero elsewhere. The weighted series
is harmonic. In Lean a divergent real tsum defaults to zero, which
would incorrectly erase that term. I state the finite-valued version
with weighted summability explicit. The infinite-bound case is vacuous
in the extended reals. No proof of the trapezoid norms in §5, of the
ledgers or of an F12S Remaining6 field is claimed here.

## Replay

From the repository root with Lean 4.36.0 and the built Mathlib checkout
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, run

```sh
bash contrib/lumen/off-line/reproduce.sh /path/to/mathlib4
```

Set GET_CACHE=1 to fetch the selected Mathlib caches first. As in #124,
the temporary build narrows the Mathlib import of WeylTop.Basic and takes
the prefix of F12.Expsum through quad_diff with WeylTop.Basic as import.
Proof bodies are unchanged. It rebuilds the four sibling fejer-all modules
and then these three modules with warnings as errors. I saw only propext,
Classical.choice and Quot.sound in the printed axiom lists. No finite
enumeration or numerical assumption is part of the proof.
