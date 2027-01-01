import PTTest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralMean
open Finset Real MeasureTheory Lumen.PolyTest Lumen.Saving Lumen.ShellEnergy
open Lumen.KL (wave wave_add wave_int)
open scoped BigOperators Classical
variable {q L M i b d : ℕ} {N ξ c γ : ℝ} {p k : ℤ × ℤ}

def mode (k : ℤ) (x : ℝ) := wave (k*x)

theorem frequency (k : ℤ) (x : ℝ) :
    mode k x = Complex.exp ((↑(2*π*(k:ℝ))*Complex.I) * (x:ℂ)) := by
  unfold mode wave
  congr 1
  push_cast
  ring

theorem mode_integral (k : ℤ) :
    (∫ x in Set.Ico (0:ℝ) 1, mode k x) = if k = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · simp [hk,mode,wave]
  have h : (↑(2*π*(k:ℝ))*Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hk))) Complex.I_ne_zero
  simp_rw [frequency]
  rw [integral_exp_mul_complex h,Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,
    show Complex.exp (↑(2*π*(k:ℝ))*Complex.I) = 1 from wave_int k,
    Complex.exp_zero,sub_self,zero_div,ite_eq_right hk]

end Lumen.IntegralMean
end
