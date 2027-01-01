import CRGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousResponse
open Finset Real MeasureTheory Lumen.NearVertex Lumen.HighLag Lumen.Translate
open scoped BigOperators Classical
variable {n H : ℕ} {N ξ β K a : ℝ} {k : ℤ × ℤ} {f : ℝ → ℝ}

def edge (n j : ℕ) : ℝ := (2*(n:ℝ)+j)/(4*n)

theorem strip (hn : 0 < n) (j : ℕ) (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, f ((2*n+j+x)/(4*n))) =
      4*n * ∫ t in edge n j..edge n (j+1), f t := by
  rw [intervalIntegral.integral_comp_add_left (fun y : ℝ => f (y/(4*n))) (2*(n:ℝ)+j),
    intervalIntegral.integral_comp_div f (by positivity : 4*(n:ℝ) ≠ 0),smul_eq_mul,add_zero]
  simp only [edge,Nat.cast_add,Nat.cast_one,add_assoc]

theorem average (hn : 0 < n) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, shiftedMean n f x) = 4 * ∫ t in Set.Ico (1/2:ℝ) (3/4), f t := by
  have hi (j : ℕ) (_ : j ∈ range n) :
      IntervalIntegrable (fun x : ℝ => f ((2*n+j+x)/(4*n))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold shiftedMean
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum hi]
  simp_rw [strip hn]
  have he (j : ℕ) (_ : j < n) : IntervalIntegrable f volume (edge n j) (edge n (j+1)) :=
    hf.intervalIntegrable _ _
  have ha : edge n 0 = 1/2 := by unfold edge; push_cast; field_simp; ring
  have hb : edge n n = 3/4 := by unfold edge; field_simp; ring
  rw [← mul_sum,intervalIntegral.sum_integral_adjacent_intervals he,ha,hb,
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  field_simp

theorem transfer (hn : 0 < n) (hf : Continuous f) {C : ℝ}
    (h : ∀ x ∈ Set.Ico (0:ℝ) 1, Sampled.realAvg (4*n) x f ≤ C) :
    4 * (∫ t in Set.Ico (1/2:ℝ) (3/4), f t) ≤ C := by
  rw [← average hn hf]
  have he : (∫ x in (0:ℝ)..1, C) = C := by simp
  refine le_trans ?_ he.le
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((continuous_shift n hf).intervalIntegrable _ _) intervalIntegrable_const
  intro x hx
  have hx' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  rw [← exactly n f hx']
  exact h _ hx'

end Lumen.ContinuousResponse
end
