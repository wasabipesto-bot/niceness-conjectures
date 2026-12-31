import PSLocal

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ProductTest
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips Lumen.PolyTest Lumen.Smoothing
open scoped BigOperators Classical
variable {q D B b i d : ℕ} {x y ρ N ξ c γ : ℝ} {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ}

variable {W : Finset ℤ} {Z : ℤ → ℝ × ℝ} {G : ℤ → ℂ}

def test (W : Finset ℤ) (Z : ℤ → ℝ × ℝ) (G : ℤ → ℂ) (f : ℝ × ℝ → ℂ) : ℂ :=
  (∑ j ∈ W, G j * f (Z j)) / (#W:ℂ)

theorem point_loss (hd : 0 < D) (hq : D ≤ q) (hr : 0 < ρ) (hb : 0 < B)
    (hf : Small f) (ht : Flat B f) (hz : InSquare z) {g : ℂ} (hg : ‖g‖ ≤ 1) :
    ‖g*smooth q D f z - g*f z‖ ≤
      64/(D*ρ) + (if closeTo B ρ z.1 ∨ closeTo B ρ z.2 then 4 else 0) := by
  rw [← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hg).trans ?_
  split
  · have h := (norm_sub_le (smooth q D f z) (f z)).trans
      (add_le_add (sup_bound hd hq hf z) (hf z))
    exact h.trans (by norm_num; positivity)
  · rename_i hn
    rw [add_zero]
    exact local_error hd hq hr hb hf ht hz (not_or.mp hn).1 (not_or.mp hn).2

theorem grid_error (hd : 0 < D) (hq : D ≤ q) (hr : 0 < ρ) (hb : 0 < B)
    (hf : Small f) (ht : Flat B f) (hz : ∀ j ∈ W, InSquare (Z j))
    (hg : ∀ j ∈ W, ‖G j‖ ≤ 1) :
    ‖test W Z G (smooth q D f) - test W Z G f‖ ≤
      64/(D*ρ) + 4*((#(boundary W Z B ρ):ℝ) / #W) := by
  by_cases hw : W = ∅
  · subst W
    simp [test]
    positivity
  have hn : 0 < (#W:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hw))
  rw [test,test,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ hn,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj =>
    point_loss hd hq hr hb hf ht (hz j hj) (hg j hj)).trans ?_)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,boundary,
      add_mul,mul_assoc,div_mul_cancel₀ _ hn.ne']
  exact le_of_eq (by ring)

end Lumen.ProductTest
end
