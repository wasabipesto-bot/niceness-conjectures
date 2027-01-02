import SCGap

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

/-- A long fast subinterval inside this slow unit. A tie at the right end is allowed. -/
def Supports (Y H : ℝ → ℝ) : Prop :=
  ∃ s ∈ unit, ∃ t ∈ Set.Icc s 1,
    Y t ≤ (⌊Y s⌋:ℝ)+1 ∧ depth (1/H s) ≤ Y t - Y s

def flag (Y H : ℝ → ℝ) : ℝ := if Supports Y H then 1 else 0

variable {Y H : ℝ → ℝ}

structure Control (Y H : ℝ → ℝ) (h ε : ℝ) : Prop where
  grows : MonotoneOn Y unit
  span : Y 1 - Y 0 ≤ h+ε
  drift : ∀ s ∈ unit, h-ε ≤ H s

theorem phase (g : Control Y H h ε) (hc : Supports Y H) :
    Int.fract (Y 0) ≤ L h ε ∨ R h ε ≤ Int.fract (Y 0) := by
  obtain ⟨s,hs,t,ht,hf,hd⟩ := hc
  rw [width_formula] at hd
  have hm := g.grows start_mem hs hs.1
  have he := g.grows (show t ∈ unit from ⟨hs.1.trans ht.1,ht.2⟩) end_mem ht.2
  have ha := g.drift s hs
  rw [L,R,width_formula,Int.fract]
  rcases (Int.floor_mono hm).eq_or_lt with eq|lt
  · rw [← eq] at hf
    left
    linarith only [hm,ha,hf,hd]
  have hn : (⌊Y 0⌋:ℝ)+1 ≤ (⌊Y s⌋:ℝ) := by
    exact_mod_cast (show ⌊Y 0⌋+1 ≤ ⌊Y s⌋ by omega)
  right
  linarith only [hn,Int.floor_le (Y s),he,ha,hd,g.span]

theorem pointwise (g : Control Y H h ε) (hh : h ∈ Set.Icc (1:ℝ) (3/2))
    (he : ε ∈ Set.Icc (0:ℝ) (1/100)) :
    flag Y H ≤ 1 - miss (L h ε) (R h ε) (Y 0) := by
  obtain ⟨hl,_,hr⟩ := edges hh he
  unfold flag
  split_ifs with hc
  · rw [at_edge hl hr (phase g hc),sub_zero]
  exact sub_nonneg.mpr ((miss_arc _ _).bounds _).2

end Lumen.SlowChildren
end
