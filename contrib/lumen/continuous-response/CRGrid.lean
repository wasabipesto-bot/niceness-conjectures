import TTModes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousResponse
open Finset Real MeasureTheory Lumen.NearVertex Lumen.HighLag Lumen.Translate
open scoped BigOperators Classical
variable {n H : ℕ} {N ξ β K a : ℝ} {k : ℤ × ℤ} {f : ℝ → ℝ}

def shiftedMean (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  (∑ j ∈ range n, f ((2*n + j + x)/(4*n))) / n

theorem indices (n : ℕ) (hx : ξ ∈ Set.Ico (0:ℝ) 1) :
    W (4*n) ξ = Ico (2*(n:ℤ)) (3*(n:ℤ)) := by
  unfold W window
  congr 1 <;> rw [Int.ceil_eq_iff] <;> push_cast <;> constructor <;> linarith only [hx.1,hx.2]

theorem exactly (n : ℕ) (f : ℝ → ℝ) (hx : ξ ∈ Set.Ico (0:ℝ) 1) :
    Sampled.realAvg (4*n) ξ f = shiftedMean n f ξ := by
  have hi := indices n hx
  unfold W at hi
  rw [Sampled.realAvg,hi,Int.card_Ico,show (3*(n:ℤ)-2*(n:ℤ)).toNat = n by omega,shiftedMean]
  congr 1
  refine sum_bij' (fun j _ => (j-2*(n:ℤ)).toNat) (fun i _ => 2*(n:ℤ)+i)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  · intro i hi'
    rw [mem_range] at hi'
    rw [mem_Ico]
    omega
  · intro j hj
    rw [mem_Ico] at hj
    omega
  · intro i _
    omega
  · intro j hj
    rw [mem_Ico] at hj
    rw [sample,← Int.cast_natCast (R:=ℝ) (j-2*(n:ℤ)).toNat,Int.toNat_of_nonneg (by omega)]
    push_cast
    congr 1
    ring

theorem continuous_shift (n : ℕ) (hf : Continuous f) : Continuous (shiftedMean n f) := by
  unfold shiftedMean
  fun_prop

end Lumen.ContinuousResponse
end
