import SSTensor

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Spectrum
open Finset Real Lumen.Fejer Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {q D : ℕ} {n : ℤ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

/-- Sampled coefficient, with the negative sign in the character. -/
def sampled (q : ℕ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :=
  (∑ j ∈ nodes q, f (point q j) * conj (character k (point q j))) / (q:ℂ)^2

def coeff (q D : ℕ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :=
  (multiplier D k:ℂ) * sampled q f k

/-- Evaluation at all real points, even with undersampled input data. -/
theorem as_poly (q D : ℕ) (f : ℝ × ℝ → ℂ) :
    smooth q D f = poly D (coeff q D f) := by
  funext z
  unfold smooth poly
  simp_rw [tensor_expand,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff,sampled,div_eq_mul_inv,sum_mul,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem contracts (q D : ℕ) (f : ℝ × ℝ → ℂ) (k : ℤ × ℤ) :
    ‖coeff q D f k‖ ≤ ‖sampled q f k‖ := by
  obtain ⟨hp,hu⟩ := multiplier_bounds D k
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem vanishes (hk : D ≤ k.1.natAbs ∨ D ≤ k.2.natAbs) (q : ℕ) (f : ℝ × ℝ → ℂ) :
    coeff q D f k = 0 := by
  rw [coeff,multiplier_edge hk,Complex.ofReal_zero,zero_mul]

theorem dc (hd : 0 < D) (q : ℕ) (f : ℝ × ℝ → ℂ) :
    coeff q D f (0,0) = quadrature q f := by
  simp only [coeff,multiplier_dc hd,Complex.ofReal_one,one_mul,sampled,
    char_zero,map_one,mul_one,quadrature]

theorem mean (hd : 0 < D) (q : ℕ) (f : ℝ × ℝ → ℂ) :
    torusMean (smooth q D f) = quadrature q f := by
  rw [as_poly,mean_poly,dc hd]

theorem recovery (q D : ℕ) (f : ℝ × ℝ → ℂ) {r : ℕ} (hr : 2*D < r)
    (hk : k ∈ box (D+1)) : sampled r (smooth q D f) k = coeff q D f k := by
  have hp : 0 < r := by omega
  rw [sampled,as_poly,recover hr hk,mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne'))]

end Lumen.Spectrum
end
