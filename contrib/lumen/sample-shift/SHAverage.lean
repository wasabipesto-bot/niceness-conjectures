import SHPoint

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

def loss (D H : ℕ) (R N ξ ε : ℝ) :=
  4*H/#(W N ξ) + (cost D H R N + 4*probability R N ξ 1 (4*ε))

theorem one_shift (hr : 0 < R) (hn : 0 < N) (hw : (H:ℝ)/N ≤ 1/4) (he : R*(H/N) ≤ ε)
    (hf : Small (poly D a)) (hl : Regular D (poly D a)) (U : ℤ × ℤ → ℂ)
    (ξ : ℝ) (hp : 0 < (#(W N ξ):ℝ)) (h : ℕ) (hh : h ∈ range H) :
    ‖empirical N ξ (original R U (poly D a)) -
      empirical N ξ (linear R N U (poly D a) h)‖ ≤ loss D H R N ξ ε := by
  let f (j : ℤ) := original R U (poly D a) (sample ξ N j)
  have hc (j : ℤ) : ‖f j‖ ≤ 2 := control hf _ _ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (av (W N ξ) (fun j => f (j+h))) _).trans ?_
  refine add_le_add ((end_avg N ξ f hc h).trans ?_) ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hh).le) (by norm_num))
      (by positivity)
  · rw [av,empirical,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ hp,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj =>
      at_index hj hr hn hw he hf hl U h hh).trans ?_)
    unfold probability
    dsimp only
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      boundary,add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact le_of_eq (by unfold W; ring)

theorem average_linear (U : ℤ × ℤ → ℂ) (F : ℝ × ℝ → ℂ) (H : ℕ) (R N ξ : ℝ) :
    (∑ h ∈ range H, empirical N ξ (linear R N U F h))/(H:ℂ) =
    empirical N ξ (fun t => cap U (digits R t)*meanShift H (R/N) F t (torus (curve R t))) := by
  unfold empirical linear meanShift
  simp only [div_eq_mul_inv,← sum_mul,← mul_assoc]
  rw [sum_comm]
  simp only [mul_sum]
  ring

end Lumen.Shift
end
