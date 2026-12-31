import SMScale
import BSRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ProductTest
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips Lumen.PolyTest Lumen.Smoothing
open scoped BigOperators Classical
variable {q D B b i d : ℕ} {x y ρ N ξ c γ : ℝ} {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ}

def tensor (q D : ℕ) (z : ℝ × ℝ) (j : ℕ × ℕ) : ℝ :=
  weight q D z.1 j.1 * weight q D z.2 j.2

def smooth (q D : ℕ) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :=
  ∑ j ∈ nodes q, (tensor q D z j:ℂ)*f (point q j)

theorem positive (q D : ℕ) (z : ℝ × ℝ) (j : ℕ × ℕ) : 0 ≤ tensor q D z j :=
  mul_nonneg (nonnegative _ _ _ _) (nonnegative _ _ _ _)

theorem split_sum (q : ℕ) (u v : ℕ → ℝ) :
    (∑ j ∈ nodes q, u j.1 * v j.2) = (∑ a ∈ range q, u a)*(∑ b ∈ range q, v b) := by
  rw [nodes,sum_product,sum_mul]
  exact sum_congr rfl fun j _ => by rw [mul_sum]

theorem mass (hd : 0 < D) (hq : D ≤ q) (z : ℝ × ℝ) :
    ∑ j ∈ nodes q, tensor q D z j = 1 := by
  unfold tensor
  rw [split_sum q (weight q D z.1) (weight q D z.2), mass_one hd hq,mass_one hd hq,one_mul]

def Small (f : ℝ × ℝ → ℂ) := ∀ z, ‖f z‖ ≤ 2

theorem term_norm (r : ℝ) (u : ℂ) :
    ‖(r:ℂ)*u‖ = |r| * ‖u‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem weighted {a : ℕ × ℕ → ℝ} (hf : Small f) (q : ℕ) :
    ‖∑ j ∈ nodes q, (a j:ℂ)*f (point q j)‖ ≤ (∑ j ∈ nodes q, |a j|)*2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [term_norm]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

theorem sup_bound (hd : 0 < D) (hq : D ≤ q) (hf : Small f) :
    Small (smooth q D f) := by
  intro z
  refine (weighted (a:=tensor q D z) hf q).trans ?_
  simp_rw [abs_of_nonneg (positive q D z _),mass hd hq,one_mul]
  exact le_rfl

end Lumen.ProductTest
end
