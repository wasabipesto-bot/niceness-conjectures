import WPPrefix

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

theorem interval_sq (x : ℕ → ℂ) (hx : ∀ r, ‖x r‖ ≤ 1) (hH : 0 < H)
    (huv : u ≤ v) (hv : v ≤ b) :
    ‖∑ r ∈ Ico u v, x r‖^2 ≤
    8*(H:ℝ)^2 + 8*((b/H:ℕ):ℝ) * ∑ k ∈ range (b/H), ‖block x H k‖^2 := by
  let f := fun k => ‖block x H k‖
  have cs : (∑ k ∈ range (b/H), f k)^2 ≤
      ((b/H:ℕ):ℝ) * ∑ k ∈ range (b/H), (f k)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range (b/H)) (fun _ => (1:ℝ)) f
  refine (pow_le_pow_left₀ (norm_nonneg _) (interval_le x hx hH huv hv) 2).trans ?_
  unfold budget
  unfold f at cs
  linarith only [cs,sq_nonneg ((H:ℝ) - ∑ k ∈ range (b/H), ‖block x H k‖)]

theorem all_intervals (x : ℕ → ℕ → ℂ) (hx : ∀ j r, ‖x j r‖ ≤ 1) (hH : 0 < H)
    (a c : ℕ → ℕ) (ha : ∀ j ∈ range n, a j ≤ c j ∧ c j ≤ b)
    (M : ℝ) (hm : ∀ k ∈ range (b/H), ∑ j ∈ range n, ‖block (x j) H k‖^2 ≤ M) :
    ∑ j ∈ range n, ‖∑ r ∈ Ico (a j) (c j), x j r‖^2 ≤
      8*n*(H:ℝ)^2 + 8*((b/H:ℕ):ℝ)^2*M := by
  refine (sum_le_sum fun j hj => interval_sq (x j) (hx j) hH
    (ha j hj).1 (ha j hj).2).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,sum_comm]
  have he := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,card_range] at he
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
  ring

end Lumen.WeightedParents
end
