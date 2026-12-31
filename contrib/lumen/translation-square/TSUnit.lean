import TSMean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translate
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.KL (wave wave_add unit_wave)
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {β t N ξ c γ : ℝ} {a : ℤ × ℤ → ℂ}

def unitCoeff (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) (k : Freq) :=
  squareCoeff D (shifted H β t a) k / 4

theorem unit_poly (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) (z : ℝ × ℝ) :
    poly (2*D) (unitCoeff D H β t a) z = powerTest H β (poly D a) t z / 4 := by
  rw [power_poly,poly,poly,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [unitCoeff]
  ring

theorem unit_mean (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    torusMean (poly (2*D) (unitCoeff D H β t a)) = (diagonal D H β t a:ℂ)/4 := by
  rw [mean_poly,unitCoeff,power_dc]

theorem power_norm (H : ℕ) (β : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) (z : ℝ × ℝ) :
    ‖powerTest H β F t z‖ = ‖meanShift H β F t z‖^2 := by
  rw [powerTest,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem unit_family (hH : 0 < H) (hf : Small (poly D a)) (β : ℝ) (M : ℕ) (τ : ℕ → ℝ) :
    Bounded M (2*D) (fun i => unitCoeff D H β (τ i) a) := by
  intro i _ z
  rw [unit_poly,norm_div,power_norm]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (small hH hf β (τ i) z) 2
  norm_num at hn ⊢
  linarith

theorem diagonal_bound (hH : 0 < H) (D : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    diagonal D H β t a ≤ ∑ k ∈ box (D+1), ‖a k‖^2 := by
  refine sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) ?_
  simpa using pow_le_pow_left₀ (norm_nonneg _) (pulse_bound hH β t k) 2

end Lumen.Translate
end
