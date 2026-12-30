import FJWave

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

theorem cross (x y : ℝ) : wave x * conj (wave y) = wave (x-y) := by
  rw [sub_eq_add_neg,wave_add]
  have he : conj (wave y) = wave (-y) := by
    rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,mul_neg,Complex.ofReal_neg,neg_mul]
  rw [he]

/-- The new row paired with the old block, in order of positive frequency. -/
theorem row (H : ℕ) (x : ℝ) :
    wave (H*x) * conj (block H x) = ∑ h ∈ Ico 1 (H+1), wave (h*x) := by
  rw [block,map_sum,mul_sum,sum_Ico_eq_sum_range,Nat.add_sub_cancel,
    ← sum_range_reflect (fun j => wave (((1+j:ℕ):ℝ)*x)) H]
  apply sum_congr rfl
  intro j hj
  rw [cross,show 1+(H-1-j) = H-j by have := mem_range.mp hj; omega,
    Nat.cast_sub (mem_range.mp hj).le,sub_mul]

theorem norm_step (H : ℕ) (x : ℝ) :
    ‖block (H+1) x‖^2 = ‖block H x‖^2 + 1 +
      2*(∑ h ∈ Ico 1 (H+1), (wave (h*x)).re) := by
  have he : block (H+1) x = wave (H*x) + block H x := by
    rw [block,sum_range_succ,add_comm,block]
  rw [he,Complex.sq_norm,Complex.normSq_add,row,Complex.re_sum,
      Complex.normSq_eq_norm_sq,unit_wave,Complex.normSq_eq_norm_sq]
  ring

theorem weight_step (hp : 1 ≤ H) (b : ℕ → ℝ) :
    (∑ h ∈ Ico 1 (H+1), (((H+1:ℕ):ℝ)-h)*b h) =
    (∑ h ∈ Ico 1 H, ((H:ℝ)-h)*b h) + ∑ h ∈ Ico 1 (H+1), b h := by
  rw [sum_Ico_succ_top hp,sum_Ico_succ_top hp b,← add_assoc,← sum_add_distrib]
  push_cast
  congr 1
  · apply sum_congr rfl
    intro j _
    ring
  · ring

theorem expansion (hp : 1 ≤ H) (x : ℝ) :
    ‖block H x‖^2 = H + 2*(∑ h ∈ Ico 1 H, ((H:ℝ)-h)*(wave (h*x)).re) := by
  induction H, hp using Nat.le_induction with
  | base => simp [block,unit_wave]
  | succ H hp ih =>
    rw [norm_step,ih,weight_step hp (fun h => (wave (h*x)).re),Nat.cast_succ]
    ring

end Lumen.Fejer
end
