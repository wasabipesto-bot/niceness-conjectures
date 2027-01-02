import CUPiece

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

/-- Open gap in a circle. Endpoints are retained by the complementary test. -/
def miss (x y z : ℝ) :=
  if 0 < Int.fract (z-x) ∧ Int.fract (z-x) < y-x then (1:ℝ) else 0

theorem miss_arc (x y : ℝ) : Arc x (y-x) (miss x y) := by
  constructor
  · intro z
    unfold miss
    split <;> norm_num
  · intro z h
    exact ite_eq_right (fun e => (not_lt.mpr h.le) e.2)
  · exact fun _ hl hr => ite_eq_left ⟨hl,hr⟩

theorem at_edge (hl : 0 ≤ x) (hr : y ≤ 1)
    (he : Int.fract z ≤ x ∨ y ≤ Int.fract z) : miss x y z = 0 := by
  apply ite_eq_right
  rintro ⟨h0,h1⟩
  have hc : Int.fract z = Int.fract (z-x)+x := by
    rw [← Int.fract_sub_intCast z ⌊z-x⌋,
      show z-(⌊z-x⌋:ℝ) = Int.fract (z-x)+x by rw [Int.fract]; ring]
    exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  rcases he with h|h <;> linarith

/-- L and R for a frozen inverse slope h and an error ε on that slope. -/
def L (h ε : ℝ) := 1 - depth (1/h) + 3/10*ε
def R (h ε : ℝ) := 1 + depth (1/h) - h - 13/10*ε

theorem width_formula (h : ℝ) : depth (1/h) = 31/100 + 3/10*h := by
  rw [depth,one_div_one_div]
  ring

theorem edges (hh : h ∈ Set.Icc (1:ℝ) (3/2)) (he : ε ∈ Set.Icc (0:ℝ) (1/100)) :
    0 ≤ L h ε ∧ L h ε < R h ε ∧ R h ε ≤ 1 := by
  rw [L,R,width_formula]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hh.1,hh.2,he.1,he.2]

theorem gap_rate (hp : 0 < h) (ε : ℝ) :
    1 - (R h ε - L h ε) = rate (1/h)/(1/h) + 8/5*ε := by
  rw [L,R,width_formula,rate]
  field_simp
  ring

end Lumen.SlowChildren
end
