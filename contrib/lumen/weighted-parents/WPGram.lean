import PPRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

def dot (x : ℕ → ℕ → ℂ) (n r s : ℕ) :=
  ∑ j ∈ range n, x j s * conj (x j r)

theorem swap (x : ℕ → ℕ → ℂ) (n r s : ℕ) :
    ‖dot x n r s‖ = ‖dot x n s r‖ := by
  have e : dot x n r s = conj (dot x n s r) := by
    simp only [dot,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
  rw [e,RCLike.norm_conj]

theorem energy (x : ℕ → ℕ → ℂ) (n : ℕ) (S : Finset ℕ) :
    ∑ j ∈ range n, ‖∑ r ∈ S, x j r‖^2 ≤ ∑ r ∈ S, ∑ s ∈ S, ‖dot x n r s‖ := by
  have eq : ((∑ j ∈ range n, ‖∑ r ∈ S, x j r‖^2 : ℝ) : ℂ) =
      ∑ r ∈ S, ∑ s ∈ S, dot x n r s := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_comm
  have he := congrArg norm eq
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at he
  rw [he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)

theorem trivial_dot {x : ℕ → ℕ → ℂ} (hx : ∀ j r, ‖x j r‖ ≤ 1)
    (n r s : ℕ) : ‖dot x n r s‖ ≤ n := by
  unfold dot
  refine (norm_sum_le _ _).trans ?_
  have hu : ∀ j ∈ range n, ‖x j s * conj (x j r)‖ ≤ (1:ℝ) := by
    intro j _
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_mul (hx _ _) (hx _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simpa using sum_le_sum hu

end Lumen.WeightedParents
end
