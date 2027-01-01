import WPBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

def cuts (b : ℕ) :=
  ((range (b+1)) ×ˢ (range (b+1))).filter (fun p => p.1 ≤ p.2)

theorem allowed (a c b : ℕ) : (a,c) ∈ cuts b ↔ a ≤ c ∧ c ≤ b := by
  simp only [cuts,mem_filter,mem_product,mem_range]
  omega

theorem has_cuts (b : ℕ) : (cuts b).Nonempty :=
  ⟨(0,0),(allowed _ _ _).mpr ⟨le_rfl,Nat.zero_le _⟩⟩

def peak (x : ℕ → ℂ) (b : ℕ) :=
  (cuts b).sup' (has_cuts b) (fun p => ‖∑ r ∈ Ico p.1 p.2, x r‖)

theorem below (x : ℕ → ℂ) (hu : u ≤ v) (hv : v ≤ b) :
    ‖∑ r ∈ Ico u v, x r‖ ≤ peak x b :=
  le_sup' (fun p : ℕ × ℕ => ‖∑ r ∈ Ico p.1 p.2, x r‖) ((allowed _ _ _).mpr ⟨hu,hv⟩)

theorem achieved (x : ℕ → ℂ) (b : ℕ) :
    ∃ p : ℕ × ℕ, (p.1 ≤ p.2 ∧ p.2 ≤ b) ∧ peak x b = ‖∑ r ∈ Ico p.1 p.2, x r‖ := by
  obtain ⟨⟨a,c⟩,hp,he⟩ := exists_mem_eq_sup' (has_cuts b)
    (fun p => ‖∑ r ∈ Ico p.1 p.2, x r‖)
  exact ⟨(a,c),(allowed _ _ _).mp hp,he⟩

variable (d : Data q A B h n b L w)
include d

theorem maximal (hsize : L^5 ≤ b^2) :
    (L:ℝ) * ∑ j ∈ range n, (peak (entry q A B h b w j) b)^2 ≤ 64*B*b^2 := by
  choose p hp he using fun j => achieved (entry q A B h b w j) b
  have ht := saving d hsize (fun j => (p j).1) (fun j => (p j).2) (fun j _ => hp j)
  simpa only [he] using ht

theorem exceptional (hsize : L^5 ≤ b^2) {ε : ℝ} (he : 0 < ε) :
    (L:ℝ) * (#((range n).filter (fun j => ε*b ≤ peak (entry q A B h b w j) b)):ℝ)
        * ε^2 ≤ 64*B := by
  let f := fun j => peak (entry q A B h b w j) b
  let T := (range n).filter (fun j => ε*b ≤ f j)
  have hx : ∑ _j ∈ T, (ε*b)^2 ≤ ∑ j ∈ range n, (f j)^2 := by
    refine (sum_le_sum (s:=T) (g:=fun j => (f j)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    exact fun j hj => pow_le_pow_left₀ (by positivity) (mem_filter.mp hj).2 _
  rw [sum_const,nsmul_eq_mul] at hx
  have hb : 0 < (b:ℝ) := by exact_mod_cast d.base
  apply le_of_mul_le_mul_right _ (pow_pos hb 2)
  change (L:ℝ) * (#T:ℝ) * ε^2 * b^2 ≤ 64*B*b^2
  rw [show (L:ℝ) * (#T:ℝ) * ε^2 * b^2 = (L:ℝ)*((#T:ℝ)*(ε*b)^2) by ring]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (maximal d hsize)

end Lumen.WeightedParents
end
