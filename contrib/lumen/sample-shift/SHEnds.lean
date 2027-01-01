import STRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

abbrev W (N ξ : ℝ) := window ξ N (1/2) (1/4)

def av (S : Finset ℤ) (f : ℤ → ℂ) := (∑ j ∈ S, f j) / (#S:ℂ)

theorem enumerate (l r : ℤ) (f : ℤ → ℂ) :
    ∑ j ∈ Ico l r, f j = ∑ j ∈ range (r-l).toNat, f (l+j) := by
  refine sum_bij' (fun j _ => (j-l).toNat) (fun i _ => l+i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro j hj
    rw [mem_Ico] at hj
    omega
  · intro i _
    omega
  · intro j hj
    rw [mem_Ico] at hj
    congr 1
    omega

theorem end_loss (l r : ℤ) (f : ℤ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 2) (h : ℕ) :
    ‖(∑ j ∈ Ico l r, f j) - ∑ j ∈ Ico l r, f (j+h)‖ ≤ 4*h := by
  rw [enumerate,enumerate]
  let n := (r-l).toNat
  let g (i : ℕ) := ∑ j ∈ range n, f (l+j+i)
  have step (i : ℕ) : ‖g (i+1)-g i‖ ≤ 4 := by
    have he : g (i+1)-g i = f (l+n+i) - f (l+↑(0:ℕ)+i) := by
      unfold g
      rw [← sum_sub_distrib,← sum_range_sub (fun j => f (l+j+i)) n]
      apply sum_congr rfl
      intro j _
      rw [show l+(j:ℤ)+↑(i+1:ℕ) = l+↑(j+1:ℕ)+i by omega]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans (by norm_num))
  have hdiff : ‖g h-g 0‖ ≤ 4*h := by
    rw [← sum_range_sub]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => step j).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
  rw [norm_sub_rev]
  simpa only [g,n,Nat.cast_zero,add_zero] using hdiff

theorem end_avg (N ξ : ℝ) (f : ℤ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 2) (h : ℕ) :
    ‖av (W N ξ) f - av (W N ξ) (fun j => f (j+h))‖ ≤ 4*h/#(W N ξ) := by
  rw [av,av,← sub_div,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (end_loss _ _ f hf h) (by positivity)

end Lumen.Shift
end
