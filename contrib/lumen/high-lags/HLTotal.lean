import HLSingle

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

open Lumen.Fejer
variable {ι : Type*} {s : Finset ι} {f : ι → ℝ} {L C : ℝ}

theorem lag_sum (hH : 0 < H) (hL : 0 < L) (hC : 0 ≤ C)
    (hb : ∀ j ∈ Ico 1 H, ‖moment s f j‖ ≤ C*#s/√(j*L)) :
    (∑ j ∈ Ico 1 H, ‖moment s f j‖) ≤ 2*C*#s*H/√(H*L) := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  calc
    _ ≤ ∑ j ∈ Ico 1 H, C*#s/√(j*L) := sum_le_sum hb
    _ = C*#s/√L * ∑ j ∈ Ico 1 H, 1/√(j:ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg j)]
      ring
    _ ≤ C*#s/√L * (2*√(H:ℝ)) :=
      mul_le_mul_of_nonneg_left (reciprocal_sum H) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hp.le]
      have hs := Real.sqrt_pos_of_pos hp
      have ht := Real.sqrt_pos_of_pos hL
      field_simp
      rw [Real.sq_sqrt hp.le]

theorem mean_square (hH : 0 < H) (hL : 0 < L) (hC : 0 ≤ C)
    (hs : 0 < (#s:ℝ)) (hb : ∀ j ∈ Ico 1 H, ‖moment s f j‖ ≤ C*#s/√(j*L)) :
    (∑ i ∈ s, ‖block H (f i)/(H:ℂ)‖^2) / (#s:ℝ) ≤ 1/(H:ℝ) + 4*C/√(H*L) := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  have hm : (∑ j ∈ Ico 1 H, ((H:ℝ)-j)*(moment s f j).re) ≤
      H*(2*C*#s*H/√(H*L)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lag_sum hH hL hC hb) hp.le)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' : (j:ℝ) ≤ H := Nat.cast_le.mpr (mem_Ico.mp hj).2.le
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sub_nonneg.mpr hj')).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg j)) (norm_nonneg _))
  simp_rw [norm_div,Complex.norm_natCast,div_pow]
  rw [show (∑ i ∈ s, ‖block H (f i)‖^2 / (H:ℝ)^2) = (∑ i ∈ s, ‖block H (f i)‖^2) / (H:ℝ)^2 by
    simp only [div_eq_mul_inv,sum_mul],total hH,div_le_iff₀ hs,div_le_iff₀ (sq_pos_of_pos hp)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  field_simp
  ring

end Lumen.HighLag
end
