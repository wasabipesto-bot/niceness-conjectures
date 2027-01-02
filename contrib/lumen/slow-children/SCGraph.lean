import SCFit
import SCSlope

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

variable (p : Row q A B b) (hr : r < b)
include p hr

theorem increasing_graph :
    StrictMonoOn (graph q (b*B) (origin A b r)) unit := by
  have hB := scale_pos p
  have hb : (0:ℝ) < b := by exact_mod_cast p.base
  have hq : 0 < q := by rcases p.exponent with h|h <;> rw [h] <;> norm_num
  have hm : 0 < (b:ℝ)*B := by positivity
  intro s hs t _ he
  have h0 := (Lumen.ParentPhases.pos (within p (sample_mem p hr hs))).le
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow h0
    (div_lt_div_of_pos_right (add_lt_add_right he (origin A b r)) hm) hq) hm

theorem chord (hx : x ∈ unit) (hx' : 0 < x) :
    ∃ t ∈ unit, graph q (b*B) (origin A b r) x - graph q (b*B) (origin A b r) 0 =
      speed q (b*B) (origin A b r) t * x := by
  have hB := scale_pos p
  have hb : (0:ℝ) < b := by exact_mod_cast p.base
  have sub : Set.Icc 0 x ⊆ unit := Set.Icc_subset_Icc le_rfl hx.2
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 x) :=
    derivative (q:=q) (by positivity : 0 < (b:ℝ)*B) (within p (sample_mem p hr (sub hs)))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (graph q (b*B) (origin A b r))
    (speed q (b*B) (origin A b r)) hx'
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  rw [sub_zero,eq_div_iff hx'.ne'] at he
  exact ⟨t,sub (Set.Ioo_subset_Icc_self ht),he.symm⟩

theorem control (hz : z ∈ segment A B) :
    Control (graph q (b*B) (origin A b r)) (speed q (b*B) (origin A b r))
      (Lumen.CurvedUnits.slope q z) (16/B) := by
  refine ⟨(increasing_graph p hr).monotoneOn,?_,?_⟩
  · obtain ⟨s,hs,he⟩ := chord p hr end_mem zero_lt_one
    rw [he,mul_one]
    linarith only [(abs_le.mp (drift_bound p hr hz hs)).2]
  intro s hs
  linarith only [(abs_le.mp (drift_bound p hr hz hs)).1]

end Lumen.SlowChildren
end
