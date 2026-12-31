import DCAddress

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DigitCenter
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing
open scoped BigOperators Classical ComplexConjugate
variable {P b r m D : ℕ} {φ : ℝ × ℝ → ℂ} {u a j : Idx}

def UnitTest (φ : ℝ × ℝ → ℂ) := ∀ z, InSquare z → ‖φ z‖ ≤ 1

def child (P b : ℕ) (φ : ℝ × ℝ → ℂ) (u a : Idx) :=
  φ (point (P*b) (combine b u a))

def average (P b : ℕ) (φ : ℝ × ℝ → ℂ) (u : Idx) :=
  (∑ a ∈ nodes b, child P b φ u a) / (b:ℂ)^2

def residual (P b : ℕ) (φ : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :=
  if InSquare z then φ z - average P b φ (address P z) else 0

theorem child_bound (h : UnitTest φ) (hu : u ∈ nodes P) (ha : a ∈ nodes b) :
    ‖child P b φ u a‖ ≤ 1 :=
  h _ (node_in (combine_mem hu ha))

theorem mean_bound (hb : 0 < b) (h : UnitTest φ) (hu : u ∈ nodes P) :
    ‖average P b φ u‖ ≤ 1 := by
  rw [average,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ nodes b, (1:ℝ) := sum_le_sum fun a ha => child_bound h hu ha
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,Parent.size]

theorem small (hp : 0 < P) (hb : 0 < b) (h : UnitTest φ) :
    Small (residual P b φ) := by
  intro z
  unfold residual
  split
  · rename_i hz
    exact (norm_sub_le _ _).trans ((add_le_add (h z hz)
      (mean_bound hb h (address_mem hp hz))).trans (by norm_num))
  · norm_num

theorem flat (hb : 0 < b) (ht : Flat (P*b) φ) : Flat (P*b) (residual P b φ) := by
  intro z w hz hw hx hy
  simp only [residual,hz,hw,↓reduceIte,ht z w hz hw hx hy]
  simp only [address,coarsen P hb hx,coarsen P hb hy]

end Lumen.DigitCenter
end
