import PIKernel
import PIArc

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}

def hits (S : Finset ℕ) (w x : ℕ → ℝ) (a l : ℝ) :=
  ∑ i ∈ S, w i * test a l (x i)

def loss (D : ℕ) (ρ : ℝ) := 2*ρ + 1/(D:ℝ) + 8/(D*ρ)

theorem cover (hd : 0 < D) (hr : 0 < ρ) (a l y : ℝ) :
    test a l y ≤ (∑ j ∈ nodesIn D l ρ, weight D D (y+(-a+ρ)) j) + 8/(D*ρ) := by
  rw [show y+(-a+ρ) = y-a+ρ by ring,test]
  split_ifs with hv
  · let p := fun j : ℕ => (j:ℝ)/D < l+2*ρ
    have he := sum_filter_add_sum_filter_not (range D) p (weight D D (y-a+ρ))
    rw [mass_one hd le_rfl] at he
    rw [← he]
    refine add_le_add le_rfl (le_trans ?_ (tail hd le_rfl hr (y-a+ρ)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => nonnegative _ _ _ _)
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,missed hd hj hv hp⟩
  exact add_nonneg (sum_nonneg (fun _ _ => nonnegative _ _ _ _)) (by positivity)

theorem accumulate (hd : 0 < D) (hr : 0 < ρ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (x : ℕ → ℝ) (a l : ℝ) :
    hits S w x a l ≤ (∑ j ∈ nodesIn D l ρ, node D S w x (-a+ρ) j)
      + (∑ i ∈ S, w i)*(8/(D*ρ)) := by
  refine (sum_le_sum (s:=S) fun i hi =>
    mul_le_mul_of_nonneg_left (cover hd hr a l (x i)) (hw i hi)).trans_eq ?_
  simp only [mul_add,mul_sum,sum_add_distrib,sum_mul,node]
  rw [sum_comm (s:=S) (t:=nodesIn D l ρ)]

theorem node_total (hd : 0 < D) (hl : 0 ≤ l) (hr : 0 < ρ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (x : ℕ → ℝ) (a : ℝ) :
    ∑ j ∈ nodesIn D l ρ, node D S w x a j ≤
      (l + (2*ρ+1/(D:ℝ)))*(∑ i ∈ S, w i) + remainder D S w x := by
  have he := sum_le_sum (s:=nodesIn D l ρ) (fun j _ => node_upper hd hw x a j)
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_add] at he
  have hD : 0 < (D:ℝ) := by exact_mod_cast hd
  have hc : (#(nodesIn D l ρ):ℝ) ≤ D := by
    exact_mod_cast (card_filter_le _ _).trans_eq (card_range D)
  have he' := add_le_add (mul_le_mul_of_nonneg_right (few_nodes hd hl hr) (sum_nonneg hw))
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ remainder D S w x from
      sum_nonneg fun _ _ => norm_nonneg _))
  apply le_of_mul_le_mul_left _ hD
  refine he.trans (he'.trans_eq ?_)
  field_simp
  ring

end Lumen.PhaseIntervals
end
