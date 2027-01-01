import CSAddress
import CSChild

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

variable [NeZero b]

def passAt (b i : ℕ) [NeZero b] (Z : Finset ℕ) (t : ℝ) : ℝ :=
  let S := letters b i (full b i t)
  if S ⊆ Z ∧ #S = 2*i then 1 else 0

def prob (b i : ℕ) [NeZero b] (Z : Finset ℕ) (N ξ : ℝ) :=
  (∑ j ∈ window ξ N (1/2) (1/4), passAt b i Z (NearVertex.sample ξ N j)) /
    (#(window ξ N (1/2) (1/4)):ℝ)

def factor (b z n : ℕ) : ℝ := (choices z (2*n) : ℝ) / (b:ℝ)^2

theorem pass_cast (i : ℕ) (Z : Finset ℕ) (t : ℝ) :
    (passAt b i Z t : ℂ) = mark Z (2*i) (letters b i (full b i t)) := by
  simp [passAt,mark,apply_ite Complex.ofReal]

theorem equal_gap (hz : Z ⊆ range b) (hn : 0 < N) (r m : ℕ) (ξ : ℝ) :
    Redraw.delta b (m+1) ((b:ℝ)^r) N ξ (fun k => readPair b r (headPair k))
      (readPair b (m+1)) (Redraw.clean (forbidden b Z)) =
    ((prob b (r+(m+1)) Z N ξ - factor b (#Z) (r+m) * prob b (r+m) Z N ξ : ℝ) : ℂ) := by
  have hb := NeZero.pos b
  simp only [Redraw.delta,empirical,prob,factor,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← mul_div_assoc,← sub_div, mul_sum,← sum_sub_distrib]
  apply congrArg (fun v : ℂ => v / (#(window ξ N (1/2) (1/4)):ℂ))
  refine sum_congr rfl fun j hj => ?_
  let t := NearVertex.sample ξ N j
  have ht : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 1/2).trans ((mem_window hn).mp hj).1
  have hz' := ProductTest.in_torus (curve ((b:ℝ)^r) t)
  rw [show m+1-1 = m by omega,show NearVertex.sample ξ N j = t by rfl,pass_cast,pass_cast,sliced b r (m+1) ht,sliced b r m ht,
    observed Z r (m+1) _ (address_mem (pow_pos hb (m+1)) hz'),
    refreshed hz r m _ (address_mem (pow_pos hb m) hz')]
  ring

end Lumen.CleanStep
end
