import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   Charging the maximum discrepancy against a change of temperature. -/
namespace Lumen.Offset
open Finset Real

private theorem scalar (x u L q : ℝ) (hq : 0 ≤ q) :
    q*x*exp u ≤ q*L*exp u + q*exp (x-L) + (exp ((1+q)*u) - exp u) := by
  have h1 : (x-u-L)*exp u ≤ exp (x-L) := by
    have h := mul_le_mul_of_nonneg_right
      ((show x-u-L ≤ x-u-L+1 by linarith).trans (add_one_le_exp _)) (exp_pos u).le
    rwa [← exp_add, show x-u-L+u = x-L by ring] at h
  have h2 := mul_le_mul_of_nonneg_right (add_one_le_exp (q*u)) (exp_pos u).le
  rw [← exp_add, show q*u+u = (1+q)*u by ring] at h2
  linarith [mul_le_mul_of_nonneg_left h1 hq]

theorem charge {ι : Type*} (s : Finset ι) (u : ι → ℝ) (x L q : ℝ)
    (hq : 0 ≤ q) (hn : (s.card : ℝ) ≤ exp L) (hx : exp x ≤ ∑ i ∈ s, exp (u i)) :
    q*x*(∑ i ∈ s, exp (u i)) ≤
    q*(L+1)*(∑ i ∈ s, exp (u i)) +
      ((∑ i ∈ s, exp ((1+q)*u i)) - ∑ i ∈ s, exp (u i)) := by
  have aux : (s.card : ℝ)*exp (x-L) ≤ ∑ i ∈ s, exp (u i) := by
    apply le_trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le)
    rwa [← exp_add, show L+(x-L) = x by ring]
  have h := sum_le_sum (s := s) (fun i _ => scalar x (u i) L q hq)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, sum_const, nsmul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left aux hq]

/-- Positive and negative deviations are both included. -/
theorem paired {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    exp x + exp (-x) ≤ exp y + exp (-y) := by
  have h := mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hy))
    (sub_nonneg.mpr (show exp (-(x+y)) ≤ 1 by rw [exp_le_one_iff]; linarith))
  rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, ← exp_add, ← exp_add,
    show y+ -(x+y) = -x by ring, show x+ -(x+y) = -y by ring] at h
  linarith

end Lumen.Offset
