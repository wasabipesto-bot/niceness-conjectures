import WPFar

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

variable (d : Data q A B h n b L w)
include d

theorem span_length : (n:ℝ) ≤ B := by
  linarith only [d.lo,d.hi,d.scale]

theorem band (hu : u+L^2 ≤ b) (hr : r ∈ Ico u (u+L^2)) (hs : s ∈ Ico u (u+L^2)) :
    ‖dot (entry q A B h b w) n r s‖ ≤
      5*B/L + (if s ∈ Ico (r+1-L) (r+L) then B else 0) := by
  have hb := d.scale
  rw [mem_Ico] at hr hs
  split_ifs with he
  · exact (trivial_dot (entry_le d) n r s).trans ((span_length d).trans
      (le_add_of_nonneg_left (by positivity)))
  rw [add_zero]
  rw [mem_Ico] at he
  by_cases hg : r+L ≤ s
  · exact far d (by omega) hg (by omega)
  rw [swap]
  exact far d (by omega) (by omega) (by omega)

theorem row (hu : u+L^2 ≤ b) (hr : r ∈ Ico u (u+L^2)) :
    ∑ s ∈ Ico u (u+L^2), ‖dot (entry q A B h b w) n r s‖ ≤ 7*B*L := by
  refine (sum_le_sum (fun s hs => band d hu hr hs)).trans ?_
  let T := Ico (r+1-L) (r+L)
  have ht : #(Ico u (u+L^2) ∩ T) ≤ 2*L := by
    refine (card_le_card inter_subset_right).trans ?_
    unfold T
    rw [Nat.card_Ico]
    omega
  have hb := d.scale
  have hL : 0 < (L:ℝ) := by exact_mod_cast d.length
  have htr : (#(Ico u (u+L^2) ∩ T):ℝ) ≤ 2*L := by exact_mod_cast ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,
    Nat.cast_pow,sum_ite_mem _ _ (fun _ => B),sum_const,nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right htr hb.le)).trans_eq ?_
  field_simp
  ring

theorem segment (hu : u+L^2 ≤ b) :
    ∑ j ∈ range n, ‖∑ r ∈ Ico u (u+L^2), entry q A B h b w j r‖^2 ≤ 7*B*L^3 := by
  refine (energy _ _ _).trans ((sum_le_sum fun r hr => row d hu hr).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,Nat.cast_pow]
  ring

end Lumen.WeightedParents
end
