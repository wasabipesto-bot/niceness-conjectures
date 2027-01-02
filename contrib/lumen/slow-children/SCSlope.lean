import SCGap

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

/-- Parent in either coordinate. A is its left endpoint in parent units. -/
structure Row (q A B : ℝ) (b : ℕ) : Prop where
  exponent : power q
  base : 0 < b
  scale : (b:ℝ) ≤ B
  low : B/8 ≤ A
  high : A+1 ≤ B

def segment (A B : ℝ) := Set.Icc (A/B) ((A+1)/B)
def origin (A : ℝ) (b r : ℕ) := (b:ℝ)*A+r

theorem of_grid (g : Grid q A B n b w) (hj : j ∈ range n) :
    Row q (A+j) B b := by
  have h : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
  exact ⟨g.power,g.base,g.scale,g.lo.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
    by linarith only [g.hi,h]⟩

variable (p : Row q A B b)
include p

theorem scale_pos : 0 < B :=
  lt_of_lt_of_le (by exact_mod_cast p.base) p.scale

theorem within (hx : x ∈ segment A B) : x ∈ Lumen.ParentPhases.domain := by
  have hp := scale_pos p
  have hl : 1/8 ≤ A/B := (le_div_iff₀ hp).mpr (by linarith only [p.low])
  have hr : (A+1)/B ≤ 1 := (div_le_one hp).mpr p.high
  exact ⟨hl.trans hx.1,hx.2.trans hr⟩

theorem sample_mem (hr : r < b) (hx : x ∈ unit) :
    (origin A b r+x)/((b:ℝ)*B) ∈ segment A B := by
  have hb : (0:ℝ) < b := by exact_mod_cast p.base
  have hp := scale_pos p
  have ht : (r:ℝ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hr
  rw [segment,Set.mem_Icc,origin]
  constructor
  · field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) r,hx.1]
  field_simp
  linarith only [ht,hx.2]

theorem slopes_close (hx : x ∈ segment A B) (hy : y ∈ segment A B) :
    |Lumen.CurvedUnits.slope q x - Lumen.CurvedUnits.slope q y| ≤ 16/B := by
  have h (u v : ℝ) (hu : u ∈ segment A B) (hv : v ∈ segment A B) (he : u ≤ v) :
      |Lumen.CurvedUnits.slope q v - Lumen.CurvedUnits.slope q u| ≤ 16/B := by
    refine (signed_gap p.exponent (within p hu) (within p hv) he).2.2.trans ?_
    have h1 := sub_le_sub hv.2 hu.1
    rw [← sub_div,add_sub_cancel_left] at h1
    linarith only [h1,mul_one_div (16:ℝ) B]
  rcases le_total y x with he|he
  · exact h _ _ hy hx he
  rw [abs_sub_comm]
  exact h _ _ hx hy he

theorem drift_bound (hr : r < b) (hz : z ∈ segment A B) (hx : x ∈ unit) :
    |speed q (b*B) (origin A b r) x - Lumen.CurvedUnits.slope q z| ≤ 16/B :=
  slopes_close p (sample_mem p hr hx) hz

end Lumen.SlowChildren
end
