import SMGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

def weight (q D : ℕ) (x : ℝ) (j : ℕ) := kernel D (x-(j:ℝ)/q) / q

theorem nonnegative (q D j : ℕ) (x : ℝ) : 0 ≤ weight q D x j := by
  unfold weight kernel
  positivity

theorem mass_one (hd : 0 < D) (hq : D ≤ q) (x : ℝ) :
    ∑ j ∈ range q, weight q D x j = 1 := by
  have h := hd.trans_le hq
  unfold weight kernel
  have he := block_sum hq x
  simp only [div_eq_mul_inv] at he ⊢
  rw [← sum_mul,← sum_mul,he]
  field_simp

theorem diff_wave (a : ℕ) (x y : ℝ) :
    ‖wave (a*x) - wave (a*y)‖ ≤ 2*π*a*|x-y| := by
  have h : wave (a*x) - wave (a*y) = (wave (a*(x-y)) - 1)*wave (a*y) := by
    rw [sub_mul,one_mul,← wave_add,mul_sub,sub_add_cancel]
  rw [h,norm_mul,unit_wave,mul_one,chord_norm]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_nonneg (Nat.cast_nonneg _)]
  ring

theorem difference (hq : D ≤ q) (x y : ℝ) :
    ∑ j ∈ range q, ‖block D (x-(j:ℝ)/q) - block D (y-(j:ℝ)/q)‖^2 ≤
    D * (2*π*D*|x-y|)^2 * q := by
  let c (a : ℕ) := wave (a*x) - wave (a*y)
  have e (j : ℕ) : block D (x-(j:ℝ)/q) - block D (y-(j:ℝ)/q) = values q D c j := by
    rw [block_values,block_values]
    simp only [values,c,sub_mul,sum_sub_distrib]
  simp_rw [e]
  rw [squares hq]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg q)
  calc
    _ ≤ ∑ _j ∈ range D, (2*π*D*|x-y|)^2 := by
      refine sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) ((diff_wave j x y).trans ?_) _
      have h := (mem_range.mp hj).le
      gcongr
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end Lumen.Smoothing
end
