import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6. Relative errors for rare balanced counts. -/

open Finset
namespace Lumen.IntervalLaw

/-- Any list of completions can depend on the edge record. The bound R is
uniform across interior strings, and C can be arbitrarily small. -/
theorem aggregate {X Y : Type*} [Fintype Y] (J : Y → Finset X)
    (p : X → ℝ) (μ R : Y → ℝ) (P : X → Y → ℝ) (C η ρ : ℝ)
    (hc : 0 ≤ C) (he : 0 ≤ η) (hm : ∀ y, 0 ≤ μ y) (hr : ∀ y, 0 ≤ R y)
    (hone : ∑ y, μ y = 1) (ht : ∑ y, R y ≤ ρ)
    (h : ∀ x y, |P x y - p x * μ y| ≤ p x * R y)
    (hJ : ∀ y, |(∑ x ∈ J y, p x) - C| ≤ η * C) :
    |(∑ y, ∑ x ∈ J y, P x y) - C| ≤ (η + (1 + η) * ρ) * C := by
  have hrow (y : Y) :
      |(∑ x ∈ J y, P x y) - C * μ y| ≤ η * C * μ y + (1 + η) * C * R y := by
    have hx : |∑ x ∈ J y, (P x y - p x * μ y)| ≤ (∑ x ∈ J y, p x) * R y := by
      rw [sum_mul]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => h x y)
    have hu : ∑ x ∈ J y, p x ≤ (1 + η) * C := by linarith [(abs_le.mp (hJ y)).2]
    rw [sum_sub_distrib, ← sum_mul] at hx
    rw [show (∑ x ∈ J y, P x y) - C * μ y =
        ((∑ x ∈ J y, p x) - C) * μ y +
        ((∑ x ∈ J y, P x y) - (∑ x ∈ J y, p x) * μ y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (hm y)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hJ y) (hm y))
      (hx.trans (mul_le_mul_of_nonneg_right hu (hr y)))
  have hsum := (abs_sum_le_sum_abs (fun y => (∑ x ∈ J y, P x y) - C * μ y) univ).trans
    (sum_le_sum fun y _ => hrow y)
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hone, mul_one,
    mul_one] at hsum
  exact hsum.trans (by linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1+η)*C)])

/-- Divide the joint estimate by the balanced event estimate. -/
theorem condition (P Q S u ε : ℝ) (hs : 0 < S) (hu : 0 < u)
    (he : 0 ≤ ε) (hlt : ε < 1) (hp : |P - u * S| ≤ ε * (u * S))
    (hq : |Q - S| ≤ ε * S) :
    0 < Q ∧ |P / Q / u - 1| ≤ 2 * ε / (1 - ε) := by
  have hl : (1 - ε) * S ≤ Q := by linarith [(abs_le.mp hq).1]
  have hpos : 0 < 1 - ε := by linarith
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hl
  refine ⟨hQ, ?_⟩
  have hnum : |P - Q * u| ≤ 2 * ε * u * S := by
    rw [show P - Q * u = (P - u * S) - u * (Q - S) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hu]
    linarith [mul_le_mul_of_nonneg_left hq hu.le]
  rw [show P / Q / u - 1 = (P - Q*u)/(Q*u) by field_simp, abs_div,
    abs_of_pos (mul_pos hQ hu), div_le_div_iff₀ (by positivity) hpos]
  linarith [mul_le_mul_of_nonneg_right hnum hpos.le,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * ε * u)]

#print axioms aggregate
#print axioms condition
end Lumen.IntervalLaw
