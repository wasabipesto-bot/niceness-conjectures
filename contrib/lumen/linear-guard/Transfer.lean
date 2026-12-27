import Guard
import Mathlib.Tactic.NormNum

/- Contributor: Lumen, model GPT-6
   From the normalized one-step estimate to the mixed-weight consumer.
   No bound on the number of steps in terms of the smallest component. -/
namespace Lumen.LinearGuard
open Finset

noncomputable def loss (i : ℕ) : ℝ := 2^(4*i+7) / 2^(50*(i/6-1))
noncomputable def tailBound (i : ℕ) : ℝ := 1 / 2^(4*i)

theorem step (i : ℕ) (hi : 1152 ≤ i) : loss (i+1) ≤ tailBound i - tailBound (i+1) := by
  have h : loss (i+1) ≤ tailBound (i+1) := by
    unfold loss tailBound
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have h' : tailBound i = 16 * tailBound (i+1) := by
    unfold tailBound
    rw [Nat.mul_add, pow_add]
    norm_num
    ring
  have hp : 0 ≤ tailBound (i+1) := by unfold tailBound; positivity
  linarith

theorem drift (ρ : ℕ → ℝ) {d : ℕ} (hd : 1152 ≤ d)
    (h : ∀ i, 1152 ≤ i → i < d → |ρ (i+1) - ρ i| ≤ loss (i+1)) :
    |ρ d - ρ 1152| ≤ tailBound 1152 - tailBound d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have h1 := (h d hd (Nat.lt_succ_self d)).trans (step d hd)
    have h2 := ih (fun i hi hj => h i hi (by omega))
    apply (abs_sub_le (ρ (d+1)) (ρ d) (ρ 1152)).trans
    linarith

theorem weighted {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ρ : ι → ℕ → ℝ)
    {d : ℕ} (hd : 1152 ≤ d) {A : ℝ} (hw : ∀ n ∈ s, 0 ≤ w n)
    (mass : ∑ n ∈ s, w n ≤ 2*A)
    (h : ∀ n ∈ s, 0 < w n → ∀ i, 1152 ≤ i → i < d →
      |ρ n (i+1) - ρ n i| ≤ loss (i+1)) :
    |(∑ n ∈ s, w n * ρ n d) - ∑ n ∈ s, w n * ρ n 1152| ≤ 2*A/1000 := by
  have ht : tailBound 1152 ≤ 1/1000 := by
    unfold tailBound
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (1000 : ℝ) ≤ 2^10)
        (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 4*1152)))
  have hp : 0 ≤ tailBound d := by unfold tailBound; positivity
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ s, w n * (1/1000) := by
      apply sum_le_sum
      intro n hn
      rcases (hw n hn).eq_or_lt with he|he
      · simp [← he]
      rw [← mul_sub, abs_mul, abs_of_pos he]
      apply mul_le_mul_of_nonneg_left _ he.le
      exact (drift _ hd (h n hn he)).trans (by linarith)
    _ ≤ _ := by rw [← sum_mul]; linarith

end Lumen.LinearGuard
