import FLMode

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstLevel
open Finset Real Lumen.KL Lumen.ParentPhases Lumen.PhaseIntervals
open scoped Classical ComplexConjugate
variable {q A b h σ t l : ℝ} {n T : ℕ}

theorem any_scale (z : Window A b n) (hq : q = 3/2 ∨ q = 2/3) (ht : 0 < T)
    {a : ℝ} {f : ℝ → ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hf : Arc a l f) :
    |(∑ j ∈ range n, f (sample q A b j)) - l*n| ≤
      11/(T:ℝ) * n + (2*(T:ℝ)^2)*(350*T*√b) := by
  have hw : ∀ _i ∈ range n, 0 ≤ (1:ℝ) := fun _ _ => zero_le_one
  have hc : controls (range n) (fun _ => 1) (sample q A b)
      (11/(T:ℝ) * n + (2*(T:ℝ)^2)*(350*T*√b)) := by
    intro c y hy hy'
    have he := discrepancy (pow_pos ht 2) (by positivity : 0 < 1/(T:ℝ)) hw
      (sample q A b) c hy hy'
    simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at he ⊢
    exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (loss_scale ht)
      (Nat.cast_nonneg _)) (combined z hq ht))
  simpa only [one_mul,sum_const,nsmul_eq_mul,card_range,mul_one] using
    brackets hw hc hl hl' hf

/-- C4.38 §2.2, uniformly in the starting point, length and endpoint conventions. -/
theorem first_level (z : Window A b n) (hq : q = 3/2 ∨ q = 2/3) (ht : 0 < T)
    (hb : (700*(T:ℝ)^4)^2 ≤ b)
    {a : ℝ} {f : ℝ → ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hf : Arc a l f) :
    |(∑ j ∈ range n, f (b*((A+j)/b)^q)) - l*n| ≤ 12*b/(T:ℝ) := by
  obtain ⟨h8,he⟩ := large_scale ht hb
  refine (any_scale z hq ht hl hl' hf).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (population z h8)
    (by positivity : 0 ≤ 11/(T:ℝ))) he).trans_eq ?_
  ring

end Lumen.FirstLevel
end
