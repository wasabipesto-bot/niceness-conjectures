import DCNodes

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DigitCenter
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing
open scoped BigOperators Classical ComplexConjugate
variable {P b r m D : ℕ} {φ : ℝ × ℝ → ℂ} {u a j : Idx}

theorem variance (P : ℕ) (hb : 0 < b) (φ : ℝ × ℝ → ℂ) (u : Idx) :
    (∑ a ∈ nodes b, ‖child P b φ u a - average P b φ u‖^2) +
      (#(nodes b):ℝ) * ‖average P b φ u‖^2 =
      ∑ a ∈ nodes b, ‖child P b φ u a‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_sub]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← Complex.re_sum,← sum_mul,child_sum P hb,mul_assoc (↑(#(nodes b)):ℂ),
    Complex.mul_conj,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem variance_bound (hb : 0 < b) (h : UnitTest φ) (hu : u ∈ nodes P) :
    (∑ a ∈ nodes b, ‖child P b φ u a - average P b φ u‖^2) ≤ (b:ℝ)^2 := by
  refine (le_add_of_nonneg_right (by positivity :
    0 ≤ (#(nodes b):ℝ) * ‖average P b φ u‖^2)).trans ?_
  rw [variance P hb]
  calc
    _ ≤ ∑ _a ∈ nodes b, (1:ℝ)^2 :=
      sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _) (child_bound h hu ha) _
    _ = _ := by rw [sum_const,nsmul_eq_mul,Parent.size]; ring

theorem input_one (hp : 0 < P) (hb : 0 < b) (hr : 0 < r) (ht : Flat (P*b) φ)
    (h : UnitTest φ) :
    input (P*(b*r)) (residual P b φ) ≤ 1 := by
  unfold input
  rw [div_le_iff₀ (by positivity),one_mul,Parent.group P (b*r) (by positivity)]
  calc
    _ ≤ ∑ _u ∈ nodes P, (r:ℝ)^2 * (b:ℝ)^2 := by
      refine sum_le_sum fun u hu => ?_
      have he := parent_sum hp hb hr ht hu (fun z => ‖z‖^2)
      rw [he,nsmul_eq_mul,Parent.size]
      exact mul_le_mul_of_nonneg_left (variance_bound hb h hu) (sq_nonneg _)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Parent.size,Nat.cast_mul,Nat.cast_mul]
      ring

end Lumen.DigitCenter
end
