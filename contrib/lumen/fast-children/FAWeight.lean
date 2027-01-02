import FAArc

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FastChildren
open Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

def gains (q A B : ℝ) (b : ℕ) (w : ℕ → ℝ) (u v : ℕ) :=
  ∑ r ∈ Ico u v, w r * success q A B b r

theorem weighted_lower (g : Grid q A B n b w) (hj : j ∈ range n)
    (ha : Regular b T w (value q A B b j)) (hu : u ≤ v) (hv : v ≤ b)
    (hblock : Block q (A+j) B b u v)
    (hz : z ∈ segment (A+j) B) (hs : Lumen.CurvedUnits.slope q z = a)
    (hh : a ∈ Set.Icc (2/3:ℝ) 1) (hε : 16/B ∈ Set.Icc (0:ℝ) (1/100)) :
    (rate a - 4*(16/B))*weight w u v - 12*b/(T:ℝ) ≤ gains q (A+j) B b w u v := by
  let l := lo a (16/B)
  let s := hi a (16/B)
  have he : 0 ≤ l ∧ l < s ∧ s ≤ 1 := arc_bounds hh hε
  have hs' := ha u v hu hv l (s-l) (sub_nonneg.mpr he.2.1.le)
    (by linarith only [he.1,he.2.2]) _ (miss_arc l s)
  have hi' : (∑ r ∈ Ico u v, w r * (1 - miss l s (value q A B b j r))) ≤
      gains q (A+j) B b w u v := by
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (g.mask r).1
    exact minorant (of_grid g hj) (lt_of_lt_of_le (mem_Ico.mp hr).2 hv) (hblock r hr) hz hs hh hε
  simp only [mul_sub,mul_one,sum_sub_distrib] at hi'
  rw [← arc_length hh,weight]
  change (1-(s-l))*_ - _ ≤ _
  linarith only [hi',(abs_le.mp hs').2]

theorem lower (g : Grid q A B n b w) (ht : 0 < T) (hb : (32*T^4)^5 ≤ b)
    (hj : j ∈ range n) (ha : Regular b T w (value q A B b j)) (hu : u ≤ v) (hv : v ≤ b)
    (hblock : Block q (A+j) B b u v)
    (hz : z ∈ segment (A+j) B) (hs : Lumen.CurvedUnits.slope q z = a)
    (hh : a ∈ Set.Icc (2/3:ℝ) 1) :
    rate a * weight w u v - 12*b/(T:ℝ) - 64 ≤ gains q (A+j) B b w u v := by
  have h := weighted_lower g hj ha hu hv hblock hz hs hh (small_drift g ht hb)
  have hB := scale_pos (of_grid g hj)
  have h' : 4*(16/B)*weight w u v ≤ 64 := by
    have h0 := (weight_bound (u:=u) (fun i => (g.mask i).2) hv).trans g.scale
    field_simp
    linarith only [h0]
  linarith only [h,h']

end Lumen.FastChildren
end
