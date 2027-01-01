import WPRow
import WPIntervals

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WeightedParents
open Finset Real Lumen.KL Lumen.ParentPhases
open scoped Classical ComplexConjugate
variable {q A B h : ℝ} {n b L r s K H u v : ℕ} {w : ℕ → ℂ} {S : Finset ℕ}

variable (d : Data q A B h n b L w)
include d

theorem whole (hk : K ∈ range (b/L^2)) :
    ∑ j ∈ range n, ‖block (entry q A B h b w j) (L^2) K‖^2 ≤ 7*B*L^3 := by
  apply segment d
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right (L^2) (Nat.succ_le_of_lt (mem_range.mp hk))).trans
    (Nat.div_mul_le_self _ _)

theorem weighted (a c : ℕ → ℕ) (ha : ∀ j ∈ range n, a j ≤ c j ∧ c j ≤ b) :
    ∑ j ∈ range n, ‖∑ r ∈ Ico (a j) (c j), entry q A B h b w j r‖^2 ≤
      8*n*(L:ℝ)^4 + 56*((b/L^2:ℕ):ℝ)^2*B*L^3 := by
  refine (all_intervals _ (entry_le d) (pow_pos d.length 2) a c ha _
    (fun _ hk => whole d hk)).trans_eq ?_
  rw [Nat.cast_pow]
  ring

theorem saving (hsize : L^5 ≤ b^2) (a c : ℕ → ℕ)
    (ha : ∀ j ∈ range n, a j ≤ c j ∧ c j ≤ b) :
    (L:ℝ) * ∑ j ∈ range n, ‖∑ r ∈ Ico (a j) (c j), entry q A B h b w j r‖^2 ≤
      64*B*b^2 := by
  have hb := d.scale
  have he : (L:ℝ)^5 ≤ (b:ℝ)^2 := by exact_mod_cast hsize
  have hk : ((b/L^2:ℕ):ℝ)*(L:ℝ)^2 ≤ b := by exact_mod_cast Nat.div_mul_le_self b (L^2)
  have h1 := mul_le_mul (span_length d) he (by positivity) hb.le
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2) hb.le
  refine (mul_le_mul_of_nonneg_left (weighted d a c ha) (by positivity)).trans ?_
  linarith only [h1,h2]

end Lumen.WeightedParents
end
