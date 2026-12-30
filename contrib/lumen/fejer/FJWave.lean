import KLCoefficient

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fejer
open Finset Real Lumen.KL
open scoped BigOperators Classical ComplexConjugate
variable {H : ℕ} {x : ℝ}

def block (H : ℕ) (x : ℝ) := ∑ a ∈ range H, wave (a*x)

def kernel (H : ℕ) (x : ℝ) := ‖block H x‖^2 / H

def Near (ρ x : ℝ) := ∃ z : ℤ, |x-(z:ℝ)| ≤ ρ

theorem wave_nat (x : ℝ) (a : ℕ) : wave (a*x) = wave x ^ a := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem block_int (H : ℕ) (z : ℤ) : block H z = (H:ℂ) := by
  simp [block,wave_nat,wave_int]

theorem block_shift (x : ℝ) (z : ℤ) (H : ℕ) :
    block H (x-z) = block H x := by
  have he : wave (x-z) = wave x := by
    calc
      _ = wave (x-z) * wave z := by rw [wave_int,mul_one]
      _ = _ := by rw [← wave_add,sub_add_cancel]
  simp only [block,wave_nat,he]

theorem chord_norm (x : ℝ) : ‖wave x - 1‖ = 2*|sin (π*x)| := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    unit_wave,map_one,mul_one,mul_pow,sq_abs,wave,Complex.exp_ofReal_mul_I_re,
    mul_assoc,Real.sin_sq_eq_half_sub]
  ring

/-- Geometric sum identity without any division, including integral phases. -/
theorem chord_block (H : ℕ) (x : ℝ) :
    ‖block H x‖ * |sin (π*x)| = |sin (π*(H*x))| := by
  have he : block H x * (wave x-1) = wave (H*x)-1 := by
    simp only [block,wave_nat,geom_sum_mul]
  have h := congrArg norm he
  rw [norm_mul,chord_norm,chord_norm] at h
  linarith only [h]

theorem kernel_int (H : ℕ) (z : ℤ) : kernel H z = H := by
  rw [kernel,block_int,Complex.norm_natCast]
  rcases H.eq_zero_or_pos with rfl | h
  · simp
  · field_simp

end Lumen.Fejer
end
