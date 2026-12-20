import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- Contributor: Lumen, model GPT-6. Balanced descent and lifting in §3. -/

open Finset
namespace Lumen.Cubic

/-- A block starting at x of length L has mean of modulus at least δ. -/
def Large (f : ℕ → ℂ) (δ : ℝ) (x L : ℕ) : Prop :=
  δ * L ≤ ‖∑ j ∈ range L, f (x + j)‖

/-- Descend to one balanced child without loss in the lower bound. -/
private theorem child (f : ℕ → ℂ) (δ : ℝ) (H x L : ℕ) (hH : 1 ≤ H) (h : 2 * H ≤ L)
    (hs : Large f δ x L) :
    ∃ y n : ℕ, x ≤ y ∧ y + n ≤ x + L ∧ H ≤ n ∧ n < L ∧ L ≤ 3 * n ∧ Large f δ y n := by
  let n := L / 2
  let m := L - n
  have he : L = n + m := by unfold m n; omega
  by_cases hl : Large f δ x n
  · exact ⟨x, n, le_rfl, by omega, by omega, by omega, by omega, hl⟩
  refine ⟨x + n, m, by omega, by omega, by omega, by omega, by omega, ?_⟩
  unfold Large at *
  rw [he, Nat.cast_add, sum_range_add] at hs
  simp_rw [← Nat.add_assoc x n] at hs
  linarith [hs.trans (norm_add_le _ _), not_le.mp hl]

/-- A small block supplies a positive multiplier. A local contraction at each
larger block preserves it all the way back to the input length. -/
theorem lift (f : ℕ → ℂ) (δ : ℝ) (H M : ℕ) (hH : 1 ≤ H) (hM : H ≤ M)
    (err : ℕ → ℝ) (R : ℝ) (herr : ∀ r, 0 ≤ err r)
    (hs : Large f δ 0 M)
    (seed : ∀ x L, x + L ≤ M → H ≤ L → L < 2 * H → Large f δ x L →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ R ∧ (L : ℝ) ^ 3 * err r ≤ R)
    (step : ∀ x L, x + L ≤ M → H ≤ L → Large f δ x L →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ R → (L : ℝ) ^ 3 * err r ≤ 27 * R →
      (L : ℝ) ^ 3 * err r ≤ R) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ R ∧ (M : ℝ) ^ 3 * err r ≤ R := by
  suffices ∀ L x : ℕ, x + L ≤ M → H ≤ L → Large f δ x L →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ R ∧ (L : ℝ) ^ 3 * err r ≤ R from
    this M 0 (by omega) hM hs
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x hx hl hlarge
    rcases lt_or_ge L (2 * H) with hlt | hge
    · exact seed x L hx hl hlt hlarge
    obtain ⟨y, n, _, hyn, hhn, hnl, hln, hy⟩ := child f δ H x L hH hge hlarge
    obtain ⟨r, hr, hrR, hsmall⟩ := ih n hnl y (hyn.trans hx) hhn hy
    refine ⟨r, hr, hrR, step x L hx hl hlarge r hr hrR ?_⟩
    have hln' : (L : ℝ) ≤ 3 * n := by exact_mod_cast hln
    calc
      _ ≤ (3 * (n : ℝ)) ^ 3 * err r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hln' _) (herr r)
      _ ≤ _ := by linarith

#print axioms lift
end Lumen.Cubic
