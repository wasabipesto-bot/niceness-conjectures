import FSRoots

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Saving
open Finset Real Lumen.ShellEnergy Lumen.DyadicEnergy
open scoped BigOperators Classical
variable {b i d M D : ℕ} {X G R N w c γ : ℝ}

namespace Scale
variable (s : Scale X G R D M)
include s

theorem first (ht : (depth M:ℝ) ≤ G) :
    4*(D:ℝ)*(32448+194688*(depth M:ℝ))*(4*(M:ℝ))^2*(3*G^10) ≤ R := by
  have hx := s.x_pos
  have hg := s.g_pos
  calc
    _ ≤ (8*X*G)*(227136*G)*(4*X*G^3)^2*(3*G^10) := by
      have h := s.twice
      have h' := s.depth_cost ht
      have h'' := s.inverse_width
      gcongr ?_ * ?_ * ?_^2 * _
    _ = X^3*(87220224*G^18) := by ring
    _ ≤ X^3*G^(10+18) := mul_le_mul_of_nonneg_left
      (s.spare 87220224 (by norm_num) 18) (by positivity)
    _ ≤ X^3*G^36 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ s.one_le_g (by decide)) (by positivity)
    _ ≤ _ := s.hr

theorem second :
    4*(D:ℝ)*(6912*(root (2*(D:ℝ)))^5)*(4*(M:ℝ))*(3*G^10) ≤ R^2 := by
  have hx := s.x_pos
  have hg := s.g_pos
  calc
    _ ≤ (8*X*G)*(6912*(4*X*G)^2)*(4*X*G^3)*(3*G^10) := by
      have h := s.twice
      have h' := s.sixth
      have h'' := s.inverse_width
      have h0 := root_nonneg (2*(D:ℝ))
      gcongr ?_ * (_ * ?_) * ?_ * _
    _ = X^4*(10616832*G^16) := by ring
    _ ≤ X^4*G^(10+16) := mul_le_mul_of_nonneg_left
      (s.spare 10616832 (by norm_num) 16) (by positivity)
    _ ≤ X^6*G^72 := mul_le_mul (pow_le_pow_right₀ s.hx (by decide))
      (pow_le_pow_right₀ s.one_le_g (by decide)) (by positivity) (by positivity)
    _ = (X^3*G^36)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) s.hr _

theorem third :
    4*(D:ℝ)*(61406100*π^2)*(4*(M:ℝ))*(3*G^10) ≤ (root R)^2 := by
  have hx := s.x_pos
  have hg := s.g_pos
  calc
    _ ≤ (8*X*G)*(61406100*4^2)*(4*X*G^3)*(3*G^10) := by
      have h := s.twice
      have h' := Real.pi_le_four
      have h'' := s.inverse_width
      gcongr ?_ * (_ * ?_^2) * ?_ * _
    _ = X^2*(94319769600*G^14) := by ring
    _ ≤ X^2*G^(10+14) := mul_le_mul_of_nonneg_left
      (s.spare 94319769600 (by norm_num) 14) (by positivity)
    _ = (X*G^12)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) s.root_large _

end Scale

end Lumen.Saving
end
