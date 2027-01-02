import SCGraph

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

/-- One exceptional set for all cuts and all arcs. The mask is fixed first. -/
def Regular (b T : ℕ) (w X : ℕ → ℝ) :=
  ∀ u v : ℕ, u ≤ v → v ≤ b → ∀ a l : ℝ, 0 ≤ l → l ≤ 1 → ∀ f : ℝ → ℝ,
    Arc a l f → |(∑ i ∈ Ico u v, w i * f (X i)) - l*(∑ i ∈ Ico u v, w i)| ≤
      12*b/(T:ℝ)

theorem good_rows (g : Grid q A B n b w) (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    ∃ E ⊆ range n, 4*(T:ℝ)^2 * (#E:ℝ) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → Regular b T w (value q A B b j) :=
  all_arcs g ht hb

def support (q A B : ℝ) (b r : ℕ) :=
  flag (graph q (b*B) (origin A b r)) (speed q (b*B) (origin A b r))

def weight (w : ℕ → ℝ) (u v : ℕ) := ∑ r ∈ Ico u v, w r

def cost (q A B : ℝ) (b : ℕ) (w : ℕ → ℝ) (u v : ℕ) :=
  ∑ r ∈ Ico u v, w r * support q A B b r

theorem at_origin (q A B : ℝ) (b j r : ℕ) :
    graph q (b*B) (origin (A+j) b r) 0 = value q A B b j r := by
  rw [graph,add_zero]
  rfl

theorem weighted (g : Grid q A B n b w) (hj : j ∈ range n)
    (ha : Regular b T w (value q A B b j)) (hu : u ≤ v) (hv : v ≤ b)
    (hz : z ∈ segment (A+j) B) (hs : Lumen.CurvedUnits.slope q z = h)
    (hh : h ∈ Set.Icc (1:ℝ) (3/2)) (hε : 16/B ∈ Set.Icc (0:ℝ) (1/100)) :
    cost q (A+j) B b w u v ≤
      (rate (1/h)/(1/h) + 8/5*(16/B))*weight w u v + 12*b/(T:ℝ) := by
  let l := L h (16/B)
  let s := R h (16/B)
  have he : 0 ≤ l ∧ l < s ∧ s ≤ 1 := edges hh hε
  have hs' := ha u v hu hv l (s-l) (sub_nonneg.mpr he.2.1.le)
    (by linarith only [he.1,he.2.2]) _ (miss_arc l s)
  have hi : cost q (A+j) B b w u v ≤
      ∑ r ∈ Ico u v, w r * (1 - miss l s (value q A B b j r)) := by
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (g.mask r).1
    have hc := control (of_grid g hj) (lt_of_lt_of_le (mem_Ico.mp hr).2 hv) hz
    rw [hs] at hc
    rw [← at_origin]
    exact pointwise hc hh hε
  simp only [mul_sub,mul_one,sum_sub_distrib] at hi
  rw [← gap_rate (by linarith only [hh.1] : 0 < h),weight]
  change _ ≤ (1-(s-l))*_ + _
  linarith only [hi,(abs_le.mp hs').1]

end Lumen.SlowChildren
end
