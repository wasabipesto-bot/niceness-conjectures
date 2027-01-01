import CSClean

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

theorem add_one (hz : Z ⊆ range b) (hs : #S ≤ n) :
    (∑ a ∈ range b, mark Z (n+1) (insert a S)) = ((#Z-n:ℕ):ℂ) * mark Z n S := by
  by_cases h : S ⊆ Z ∧ #S = n
  · have he (a : ℕ) : mark Z (n+1) (insert a S) = if a ∈ Z \ S then 1 else 0 := by
      by_cases ha : a ∈ S
      · simp [mark,ha,h.2]
      · simp [mark,ha,card_insert_of_notMem ha,insert_subset_iff,h.1,h.2]
    simp_rw [he]
    rw [sum_ite_mem,inter_eq_right.mpr (sdiff_subset.trans hz),sum_const,nsmul_eq_mul,
      card_sdiff_of_subset h.1,h.2,mark,ite_eq_left h,mul_one]
  · rw [show mark Z n S = 0 from ite_eq_right h,mul_zero]
    refine sum_eq_zero fun a _ => ite_eq_right ?_
    intro ha
    have hc := card_insert_le a S
    exact h ⟨(insert_subset_iff.mp ha.1).2,by have := ha.2; omega⟩

def choices (z n : ℕ) := (z-n)*(z-n-1)

theorem add_pair (hz : Z ⊆ range b) (hs : #S ≤ n) :
    (∑ a ∈ nodes b, mark Z (n+2) (insert a.1 (insert a.2 S))) =
      (choices (#Z) n : ℂ) * mark Z n S := by
  rw [nodes,sum_product,sum_comm]
  have h (y : ℕ) := add_one hz (show #(insert y S) ≤ n+1 from
    (card_insert_le _ _).trans (Nat.add_le_add_right hs _))
  simp_rw [h]
  rw [← mul_sum,add_one hz hs,choices,Nat.cast_mul,← Nat.sub_sub]
  ring

end Lumen.CleanStep
end
