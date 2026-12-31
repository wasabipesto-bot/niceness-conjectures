import SMMove

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

def Far (ρ x : ℝ) := ∀ z : ℤ, ρ ≤ |x-(z:ℝ)|

theorem interior (hf : Far ρ x) : KL.Inside ρ (x-⌊x⌋) := by
  have ha := hf ⌊x⌋
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))] at ha
  have hb := hf (⌊x⌋+1)
  push_cast at hb
  rw [abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one _))] at hb
  exact ⟨ha,by linarith only [hb]⟩

theorem sine (hr : 0 < ρ) (hf : Far ρ x) : 2*ρ ≤ |sin (π*(x-⌊x⌋))| := by
  have hi := interior hf
  have h1 := hi.1.trans hi.2
  have hp : 0 < π*ρ := by positivity
  have ha := Real.mul_abs_le_abs_sin
    (show |π*ρ| ≤ π/2 by rw [abs_of_pos hp]; nlinarith only [h1,pi_pos])
  rw [abs_of_pos hp,show 2/π*(π*ρ) = 2*ρ by field_simp] at ha
  rw [abs_of_pos (KL.sine_pos hr (KL.strip_self (by linarith only [h1])))] at ha
  exact ha.trans ((KL.sine_floor hr hi).trans (le_abs_self _))

theorem short_block (hr : 0 < ρ) (hf : Far ρ x) (hh : 1 ≤ H*ρ) :
    ‖block H x‖ ≤ H/2 := by
  rw [← block_shift x ⌊x⌋ H]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*ρ)
  refine (mul_le_mul_of_nonneg_left (sine hr hf) (norm_nonneg _)).trans ?_
  rw [chord_block]
  exact (abs_sin_le_one _).trans (by linarith only [hh])

theorem chord (a : ℕ) (x : ℝ) :
    ‖wave (a*x)-1‖ = ‖block a x‖ * ‖wave x-1‖ := by
  rw [chord_norm,chord_norm,mul_left_comm ‖block a x‖,chord_block]

theorem chord_sq (x : ℝ) : ‖wave x-1‖^2 = 2 - 2*(wave x).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
      unit_wave,map_one,mul_one]
  ring

end Lumen.Smoothing
end
