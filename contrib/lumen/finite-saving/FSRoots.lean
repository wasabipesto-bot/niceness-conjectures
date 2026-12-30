import FSGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Saving
open Finset Real Lumen.ShellEnergy Lumen.DyadicEnergy
open scoped BigOperators Classical
variable {b i d M D : ℕ} {X G R N w c γ : ℝ}

namespace Scale
variable (s : Scale X G R D M)
include s

theorem reserve : (10:ℝ)^12 ≤ G^10 :=
  le_trans (by norm_num : (10:ℝ)^12 ≤ 16^10) (pow_le_pow_left₀ (by norm_num) s.hg 10)

theorem cutoff : 2*(D:ℝ) ≤ 4*X*G := by linarith only [s.freq]

theorem twice : 4*(D:ℝ) ≤ 8*X*G := by linarith only [s.freq]

theorem inverse_width : 4*(M:ℝ) ≤ 4*X*G^3 := by linarith only [s.count]

theorem sixth : (root (2*(D:ℝ)))^5 ≤ (4*X*G)^2 := by
  have hd := s.freq_pos
  have hl : 1 ≤ 2*(D:ℝ) := by
    have h : 0 < D := by exact_mod_cast hd
    have hh : (1:ℝ) ≤ D := by exact_mod_cast h
    linarith only [hh]
  have he := root_cube (zero_le_one.trans hl)
  have h1 : 1 ≤ root (2*(D:ℝ)) := by
    apply (pow_le_pow_iff_left₀ zero_le_one (root_nonneg _) (by decide : 3 ≠ 0)).mp
    rw [he,one_pow]
    exact hl
  refine (pow_le_pow_right₀ h1 (by decide : 5 ≤ (6:ℕ))).trans ?_
  rw [show (6:ℕ) = 3*2 by decide,pow_mul,he]
  exact pow_le_pow_left₀ (by positivity) s.cutoff 2

theorem root_large : X*G^12 ≤ root R := by
  have hx := s.x_pos
  have hg := s.g_pos
  apply (pow_le_pow_iff_left₀ (by positivity) (root_nonneg R) (by decide : 3 ≠ 0)).mp
  rw [root_cube s.r_pos.le,mul_pow,← pow_mul]
  exact s.hr

theorem spare (a : ℝ) (ha : a ≤ 10^12) (k : ℕ) : a*G^k ≤ G^(10+k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (ha.trans s.reserve) (pow_nonneg s.g_pos.le _)

theorem depth_cost (ht : (depth M:ℝ) ≤ G) :
    32448 + 194688*(depth M:ℝ) ≤ 227136*G := by
  linarith only [ht,s.one_le_g]

end Scale

end Lumen.Saving
end
