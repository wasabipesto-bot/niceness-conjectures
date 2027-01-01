import WPGram

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

def block (x : ℕ → ℂ) (H k : ℕ) := ∑ r ∈ Ico (k*H) (k*H+H), x r

def budget (x : ℕ → ℂ) (H K : ℕ) :=
  (H:ℝ) + ∑ k ∈ range K, ‖block x H k‖

theorem tail_le (x : ℕ → ℂ) (hx : ∀ r, ‖x r‖ ≤ 1) (hu : u ≤ v+H) :
    ‖∑ r ∈ Ico v u, x r‖ ≤ H := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ => hx r).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
  exact_mod_cast (show u-v ≤ H by omega)

theorem full_le (x : ℕ → ℂ) (H K : ℕ) :
    ‖∑ r ∈ range (K*H), x r‖ ≤ ∑ k ∈ range K, ‖block x H k‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul,sum_range_succ,← sum_range_add_sum_Ico x (Nat.le_add_right (K*H) H)]
    exact (norm_add_le _ _).trans (add_le_add ih le_rfl)

theorem prefix_le (x : ℕ → ℂ) (hx : ∀ r, ‖x r‖ ≤ 1) (hH : 0 < H) (hu : u ≤ b) :
    ‖∑ r ∈ range u, x r‖ ≤ budget x H (b/H) := by
  have hv := Nat.div_mul_le_self u H
  have htail : u ≤ u/H*H + H := by
    have he := Nat.lt_mul_div_succ u hH
    rw [Nat.mul_add,mul_one,mul_comm] at he
    exact he.le
  rw [← sum_range_add_sum_Ico x hv,budget,add_comm (H:ℝ)]
  refine (norm_add_le _ _).trans (add_le_add ((full_le x H (u/H)).trans ?_)
    (tail_le x hx htail))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_div_right hu))
    (fun _ _ _ => norm_nonneg _)

theorem interval_le (x : ℕ → ℂ) (hx : ∀ r, ‖x r‖ ≤ 1) (hH : 0 < H)
    (huv : u ≤ v) (hv : v ≤ b) : ‖∑ r ∈ Ico u v, x r‖ ≤ 2 * budget x H (b/H) := by
  rw [sum_Ico_eq_sub x huv,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (prefix_le x hx hH hv)
    (prefix_le x hx hH (huv.trans hv)))

end Lumen.WeightedParents
end
