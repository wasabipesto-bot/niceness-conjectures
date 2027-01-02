import FAFreeze

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FastChildren
open Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

theorem in_gap (hl : 0 ≤ x) (hr : y ≤ 1)
    (h1 : x < Int.fract z) (h2 : Int.fract z < y) :
    miss x y z = 1 := by
  have he : Int.fract (z-x) = Int.fract z-x := by
    rw [← Int.fract_sub_intCast (z-x) ⌊z⌋,
      show z-x-(⌊z⌋:ℝ) = Int.fract z-x by rw [Int.fract]; ring]
    exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  exact ite_eq_left ⟨by linarith only [he,h1],by linarith only [he,h2]⟩

def lo (a ε : ℝ) := left a + -(2*ε)
def hi (a ε : ℝ) := right a - -(2*ε)

theorem arc_bounds (ha : a ∈ Set.Icc (2/3:ℝ) 1) (he : ε ∈ Set.Icc (0:ℝ) (1/100)) :
    0 ≤ lo a ε ∧ lo a ε < hi a ε ∧ hi a ε ≤ 1 :=
  separated ha (abs_le.mpr ⟨by linarith only [he.2],by linarith only [he.1]⟩)

theorem arc_length (ha : a ∈ Set.Icc (2/3:ℝ) 1) (ε : ℝ) :
    1-(hi a ε-lo a ε) = rate a - 4*ε := by
  rw [hi,lo,(formulas ha.1).1,(formulas ha.1).2,rate]
  ring

theorem accept_eq (ha : a ∈ Set.Icc (2/3:ℝ) 1) (he : ε ∈ Set.Icc (0:ℝ) (1/100)) (z : ℝ) :
    1 - miss (lo a ε) (hi a ε) z = accept (-(2*ε)) a z := by
  obtain ⟨hl,_,hr⟩ := arc_bounds ha he
  unfold accept
  split_ifs with h
  · rw [at_edge hl hr h,sub_zero]
  push Not at h
  rw [in_gap hl hr h.1 h.2,sub_self]

def success (q A B : ℝ) (b r : ℕ) :=
  hit (graph q (b*B) (origin A b r)) (speed q (b*B) (origin A b r))

theorem minorant (p : Row q (A+j) B b) (hr : r < b) (hs : InBand q (A+j) B b r)
    (hz : z ∈ segment (A+j) B) (ha : Lumen.CurvedUnits.slope q z = a)
    (ha' : a ∈ Set.Icc (2/3:ℝ) 1) (he : 16/B ∈ Set.Icc (0:ℝ) (1/100)) :
    1 - miss (lo a (16/B)) (hi a (16/B)) (value q A B b j r) ≤ success q (A+j) B b r := by
  rw [accept_eq ha' he,← at_origin]
  exact (comparison (freeze p hr hs hz ha ha') (by linarith only [he.2])).1

end Lumen.FastChildren
end
