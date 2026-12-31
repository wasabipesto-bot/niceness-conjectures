import PCGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Parent
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {P L T D b m : ℕ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

def hat (P : ℕ) (g : Idx → ℂ) (k : ℤ × ℤ) :=
  (∑ u ∈ nodes P, g u * conj (character k (point P u))) / (P:ℂ)^2

theorem pairing (hP : 0 < P) (T : ℕ) (g : Idx → ℂ) :
    (∑ u ∈ nodes P, g u * conj (poly T (hat P g) (point P u))) =
    (((∑ k ∈ box (T+1), ‖hat P g k‖^2) * (P:ℝ)^2 : ℝ):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [poly,map_sum,map_mul,mul_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have hu : (∑ u ∈ nodes P, g u * conj (character k (point P u))) =
      hat P g k * (P:ℂ)^2 := by
    rw [hat,div_mul_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hP.ne'))]
  simp_rw [mul_left_comm (g _) (conj (hat P g k))]
  rw [← mul_sum,hu,← mul_assoc,Complex.conj_mul',Complex.ofReal_pow]

theorem bessel (hT : 2*T < P) (g : Idx → ℂ) :
    ∑ k ∈ box (T+1), ‖hat P g k‖^2 ≤ (∑ u ∈ nodes P, ‖g u‖^2) / (P:ℝ)^2 := by
  have hP : 0 < P := by omega
  apply (le_div_iff₀ (by positivity)).mpr
  have h := norm_sum_le (nodes P) (fun u => g u * conj (poly T (hat P g) (point P u)))
  rw [pairing hP,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  have hc := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum] at hc
  have e : (∑ u ∈ nodes P, 2 * ‖g u * conj (poly T (hat P g) (point P u))‖) ≤
      (∑ u ∈ nodes P, ‖g u‖^2) + ∑ u ∈ nodes P, ‖poly T (hat P g) (point P u)‖^2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [norm_mul,RCLike.norm_conj]
    nlinarith [sq_nonneg (‖g u‖ - ‖poly T (hat P g) (point P u)‖)]
  rw [parseval hT] at e
  linarith

theorem square_mean (hL : 0 < L) (g : Idx → ℂ) :
    ‖(∑ j ∈ nodes L, g j) / (L:ℂ)^2‖^2 ≤
      (∑ j ∈ nodes L, ‖g j‖^2) / (L:ℝ)^2 := by
  have h := weighted_cs (nodes L) (fun _ => ((L:ℝ)^2)⁻¹) g
    (fun _ => by positivity) (by rw [sum_const,nsmul_eq_mul,size,mul_inv_cancel₀ (by positivity)])
  rw [← mul_sum,← mul_sum,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast] at h
  rwa [div_eq_inv_mul,div_eq_inv_mul]

end Lumen.Parent
end
