import Potential

/- Contributor: Lumen, model GPT-6
   The two projections in a step come from a common earlier depth.
   A charge paid there may be spent once at the lagged step. -/
namespace Lumen.Offset
open Finset Real

def bank (B : ℕ → ℝ) (h i : ℕ) : ℝ :=
  (∑ k ∈ range i, B k) - ∑ k ∈ range (i+1-h), B k

theorem bank_pos (B : ℕ → ℝ) {h : ℕ} (hh : 1 ≤ h) (hb : ∀ k, 0 ≤ B k)
    (i : ℕ) : 0 ≤ bank B h i := by
  apply sub_nonneg.mpr
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => hb k)

theorem bank_step (B : ℕ → ℝ) {h i : ℕ} (hi : h ≤ i+1) :
    bank B h (i+1) = bank B h i + B i - B (i+1-h) := by
  unfold bank
  rw [show i+1+1-h = i+1-h+1 by omega, sum_range_succ, sum_range_succ B (i+1-h)]
  ring

theorem delayed (A B : ℕ → ℝ) {h d N : ℕ} (hh : 1 ≤ h) (hd : h ≤ d)
    (hb : ∀ k, 0 ≤ B k) {c M : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ M)
    (init : ∀ i ≤ d, A i + bank B h i + 1 ≤ M)
    (step : ∀ i, d ≤ i → i < N →
      A (i+1) ≤ A i - B i + B (i+1-h) + c*(A (i+1-h)+1)) :
    A N ≤ M * exp (N*c) := by
  let W := fun i => A i + bank B h i + 1
  have hW : ∀ i ≤ N, W i ≤ M * exp (i*c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hnd : n ≤ d
      · exact (init n hnd).trans (le_mul_of_one_le_right hm (one_le_exp (by positivity)))
      obtain _ | i := n
      · omega
      have hs : W (i+1) ≤ W i + c*W (i+1-h) := by
        unfold W
        rw [bank_step B (by omega)]
        linarith [step i (by omega) hn, mul_nonneg hc (bank_pos B hh hb (i+1-h))]
      have hprev := ih i (by omega) (by omega)
      have hlag : W (i+1-h) ≤ M * exp (i*c) := by
        apply le_trans (ih (i+1-h) (by omega) (by omega))
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by exact_mod_cast
            (show i+1-h ≤ i by omega)) hc)) hm
      apply le_trans hs
      apply le_trans (add_le_add hprev (mul_le_mul_of_nonneg_left hlag hc))
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
      nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp c)
        (mul_nonneg hm (exp_pos (↑i*c)).le)]
  have ht := hW N le_rfl
  unfold W at ht
  linarith [bank_pos B hh hb N]

end Lumen.Offset
