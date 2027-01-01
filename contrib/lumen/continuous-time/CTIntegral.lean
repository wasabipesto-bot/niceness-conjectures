import CTMid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousTime
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ}

open MeasureTheory

def uniform (f : ℝ → ℝ) := 4 * ∫ t in Set.Ico (1/2:ℝ) (3/4), f t

theorem adjacent (g : Grid M R N w) {f : ℝ → ℝ} (hc : Continuous f) :
    uniform f = 4 * ∑ j ∈ range M, ∫ t in start w j..start w (j+1), f t := by
  rw [uniform,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _)]
  rw [show start w 0 = 1/2 by simp [start],show start w M = 3/4 by rw [start,g.hm]; norm_num]

theorem midpoint (g : Grid M R N w) {f : ℝ → ℝ} (hc : Continuous f) {B : ℝ}
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, |t-u| ≤ w/2 → |f t - f u| ≤ B) :
    |(∑ j ∈ range M, 4*w*f (center w j)) - uniform f| ≤ B := by
  rw [adjacent g hc,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ∑ _j ∈ range M, 4*(B*w) = B := by
    rw [sum_const,card_range,nsmul_eq_mul]
    linarith only [congrArg (fun x : ℝ => B*x) g.hm]
  refine le_trans (sum_le_sum ?_) he.le
  intro j hj
  have hn : start w (j+1) = start w j + w := by simp [start]; ring
  have hw := g.hw
  have hle : start w j ≤ start w (j+1) := by linarith only [hw,hn]
  have hi : ‖∫ t in start w j..start w (j+1), f (center w j) - f t‖ ≤
      B * |start w (j+1) - start w j| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hle,hn] at ht
    obtain ⟨ht',hu,hd⟩ := center_dist g hj (Set.Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact hv t ht' _ hu hd
  have hdiff : start w (j+1) - start w j = w := by linarith only [hn]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,hdiff,smul_eq_mul,Real.norm_eq_abs,abs_of_pos hw] at hi
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

end Lumen.ContinuousTime
end
