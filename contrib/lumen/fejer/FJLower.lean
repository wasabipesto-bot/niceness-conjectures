import FJWave

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

theorem block_lower (hp : 0 < H) (hx : Near (1/(2*H)) x) :
    2/π*H ≤ ‖block H x‖ := by
  obtain ⟨z,hz⟩ := hx
  by_cases h : x - z = 0
  · rw [sub_eq_zero.mp h,block_int,Complex.norm_natCast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg H)
      ((div_le_one pi_pos).mpr two_le_pi)
  rw [← block_shift x z H]
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have he : |π*(H*(x-z))| = H*|π*(x-z)| := by
    rw [mul_left_comm,abs_mul,abs_of_pos hh]
  have hk : |π*(H*(x-z))| ≤ π/2 := by
    rw [he,abs_mul,abs_of_pos pi_pos,mul_left_comm]
    have hz' := (le_div_iff₀ (by positivity : 0 < 2*(H:ℝ))).mp hz
    linarith only [mul_le_mul_of_nonneg_left hz' pi_pos.le]
  have hm := Real.mul_abs_le_abs_sin hk
  rw [he,← mul_assoc,← chord_block] at hm
  exact le_of_mul_le_mul_right (hm.trans
    (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (norm_nonneg _)))
    (abs_pos.mpr (mul_ne_zero pi_pos.ne' h))

theorem kernel_lower (hp : 0 < H) (hx : Near (1/(2*H)) x) :
    (4/π^2)*H ≤ kernel H x := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  rw [kernel,le_div_iff₀ hh]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (block_lower hp hx) 2)
  exact le_of_eq (by ring)

end Lumen.Fejer
end
