import FJCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

variable {L M : ℝ}

/-- The endpoint h = 1 is charged to √1 − √0. -/
theorem reciprocal_sum (H : ℕ) :
    (∑ h ∈ Ico 1 H, 1 / √(h:ℝ)) ≤ 2*√(H:ℝ) := by
  have step (i : ℕ) :
      1 / √((i+1:ℕ):ℝ) ≤ 2*√((i+1:ℕ):ℝ) - 2*√(i:ℝ) := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (√((i:ℝ)+1) - √(i:ℝ)),
      Real.sq_sqrt (by positivity : 0 ≤ (i:ℝ)+1),Real.sq_sqrt (Nat.cast_nonneg i)]
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (H-1), (2*√((i+1:ℕ):ℝ) - 2*√(i:ℝ)) := by
      exact sum_le_sum fun i _ => by rw [Nat.add_comm 1]; exact step i
    _ = 2*√((H-1:ℕ):ℝ) := by
      rw [sum_range_sub (fun i => 2*√(i:ℝ))]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le H 1))) (by norm_num)

theorem sum_bound (hp : 0 < H) (hl : 0 < L) (hm : 0 ≤ M)
    (b : ℕ → ℝ)
    (hb : ∀ h ∈ Ico 1 H, b h ≤ 4*M*√(h*L) + 9/√(h*L)) :
    (∑ h ∈ Ico 1 H, b h) ≤ H*(4*M*√(H*L) + 18/√(H*L)) := by
  have hH : 0 < (H:ℝ) := by exact_mod_cast hp
  have h1 : (∑ h ∈ Ico 1 H, 4*M*√(h*L)) ≤ H*(4*M*√(H*L)) := by
    refine (sum_le_card_nsmul _ _ (4*M*√(H*L)) (fun h hh => ?_)).trans ?_
    · have hi : (h:ℝ) ≤ H := Nat.cast_le.mpr (mem_Ico.mp hh).2.le
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right hi hl.le)) (by positivity)
    · rw [nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le H 1)) (by positivity)
  have h2 : (∑ h ∈ Ico 1 H, 9/√(h*L)) ≤ H*(18/√(H*L)) := by
    calc
      _ = 9/√L * ∑ h ∈ Ico 1 H, 1/√(h:ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [Real.sqrt_mul (Nat.cast_nonneg h)]
        ring
      _ ≤ 9/√L * (2*√(H:ℝ)) :=
        mul_le_mul_of_nonneg_left (reciprocal_sum _) (by positivity)
      _ = _ := by
        have hs := Real.sqrt_pos_of_pos hH
        have ht := Real.sqrt_pos_of_pos hl
        rw [Real.sqrt_mul hH.le]
        field_simp
        linarith only [Real.sq_sqrt hH.le]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,mul_add (H:ℝ)]
  exact add_le_add h1 h2

end Lumen.Fejer
end
