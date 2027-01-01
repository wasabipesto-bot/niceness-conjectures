import TTRecord
import SHRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Replacement
open Real

theorem root_loss {z : ℂ} {B C x : ℝ} (hb : 1 ≤ B) (hx : 0 ≤ x) (hc : 0 ≤ C)
    (hz : ‖z‖^2 ≤ C*B^(-3*x)) : ‖z‖ ≤ √C*B^(-(x/2)) := by
  have hb' : 0 < B := by linarith
  calc
    ‖z‖ = √(‖z‖^2) := (sqrt_sq (norm_nonneg z)).symm
    _ ≤ √(C * B^(-3*x)) := sqrt_le_sqrt hz
    _ = √C * B^(-3*x/2) := by rw [sqrt_mul hc,sqrt_eq_rpow (B^(-3*x)),← rpow_mul hb'.le]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity)

theorem combine {a p z : ℂ} {A B C D x : ℝ} (hb : 1 ≤ B) (hx : 0 ≤ x)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h₁ : ‖p-a‖ ≤ A*B^(-(x/2))) (h₂ : ‖p-z‖ ≤ D*B^(-x))
    (h₃ : ‖z‖^2 ≤ C*B^(-3*x)) :
    ‖a‖ ≤ (A+D+√C)*B^(-(x/2)) := by
  rw [norm_sub_rev] at h₁
  rw [add_mul,add_mul]
  have hw := h₂.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hb (show -x ≤ -(x/2) by linarith)) hd)
  calc
    ‖a‖ = ‖(a-p+(p-z))+z‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ hw)) (root_loss hb hx hc h₃))

end Lumen.Replacement
end
