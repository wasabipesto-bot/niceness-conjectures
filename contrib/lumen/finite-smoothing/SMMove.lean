import SMWeights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

theorem cs (hq : D ≤ q) (x y u : ℝ) :
    ∑ j ∈ range q, ‖block D (u-(j:ℝ)/q)‖ *
      ‖block D (x-(j:ℝ)/q) - block D (y-(j:ℝ)/q)‖ ≤
      (D:ℝ)*q*(2*π*D*|x-y|) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq (range q)
    (fun j => ‖block D (u-(j:ℝ)/q)‖)
    (fun j => ‖block D (x-(j:ℝ)/q) - block D (y-(j:ℝ)/q)‖)).trans ?_
  rw [block_sum hq]
  exact (mul_le_mul_of_nonneg_left (difference hq x y) (by positivity)).trans_eq (by ring)

theorem norm_comparison (u v : ℂ) :
    |‖u‖^2-‖v‖^2| ≤ ‖u‖*‖u-v‖ + ‖v‖*‖u-v‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),← add_mul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

theorem movement (hq : D ≤ q) (x y : ℝ) :
    ∑ j ∈ range q, |‖block D (x-(j:ℝ)/q)‖^2-‖block D (y-(j:ℝ)/q)‖^2| ≤
      4*π*D*|x-y| * D * q := by
  refine (sum_le_sum (s:=range q) fun j _ => norm_comparison
    (block D (x-(j:ℝ)/q)) (block D (y-(j:ℝ)/q))).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (cs hq x y x) (cs hq x y y)).trans_eq (by ring)

theorem translation (hd : 0 < D) (hq : D ≤ q) (x y : ℝ) :
    ∑ j ∈ range q, |weight q D x j - weight q D y j| ≤ 4*π*D*|x-y| := by
  have hp : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  have hp' : 0 < (q:ℝ) := Nat.cast_pos.mpr (hd.trans_le hq)
  unfold weight kernel
  simp only [← sub_div,abs_div,abs_of_pos hp,abs_of_pos hp']
  have h := movement hq x y
  simp only [div_eq_mul_inv] at h ⊢
  rw [← sum_mul,← sum_mul,mul_inv_le_iff₀ hp',mul_inv_le_iff₀ hp]
  exact h.trans_eq (by ring)

end Lumen.Smoothing
end
