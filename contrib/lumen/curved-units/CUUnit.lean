import CUPowers
import CUCompare

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CurvedUnits
open Real Finset Lumen.Moving Lumen.FirstLevel
open scoped Classical
variable {Y F : ℝ → ℝ} {a y ε x t r v q b A σ : ℝ} {n i K : ℕ}

structure Cell (q b x : ℝ) : Prop where
  exponent : power q
  base : 0 < b
  low : b/8 ≤ x
  high : x+1 ≤ b
  bounds : ∀ t ∈ unit, 2/3 ≤ speed q b x t ∧ speed q b x t ≤ 1

variable (c : Cell q b x)
include c

theorem location (ht : t ∈ unit) : (x+t)/b ∈ Lumen.ParentPhases.domain := by
  rw [Lumen.ParentPhases.domain,Set.mem_Icc,le_div_iff₀ c.base,div_le_iff₀ c.base]
  constructor <;> linarith only [c.low,c.high,ht.1,ht.2]

theorem local_gap (ht : t ∈ unit) : |speed q b x t-speed q b x 0| ≤ 16/b := by
  have hb := c.base
  have h := (signed_gap c.exponent (location c start_mem) (location c ht)
    (div_le_div_of_nonneg_right (by linarith only [ht.1]) hb.le)).2.2
  refine h.trans ?_
  field_simp
  linarith only [ht.2]

theorem step (hr : r ∈ unit) (ht : t ∈ unit) (hlt : r < t) :
    ∃ u ∈ unit, graph q b x t - graph q b x r = speed q b x u * (t-r) := by
  have hi : Set.Icc r t ⊆ unit := Set.Icc_subset_Icc hr.1 ht.2
  have hd := fun v (hv : v ∈ Set.Icc r t) => derivative (q:=q) c.base (location c (hi hv))
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (graph q b x) (speed q b x) hlt
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => hd v (Set.Ioo_subset_Icc_self hv))
  exact ⟨u,hi (Set.Ioo_subset_Icc_self hu),by rw [he,div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']⟩

theorem model : Model (graph q b x) (speed q b x) (speed q b x 0) (16/b) := by
  have hb := c.base
  refine ⟨fun t ht => (derivative c.base (location c ht)).continuousAt.continuousWithinAt,
    ?_,?_,c.bounds,c.bounds 0 start_mem,fun _ ht => local_gap c ht,?_⟩
  · intro r hr t ht h
    obtain ⟨u,hu,he⟩ := step c hr ht h
    have hp : 0 < speed q b x u := by linarith only [(c.bounds _ hu).1]
    rw [← sub_pos,he]
    exact mul_pos hp (sub_pos.mpr h)
  · obtain ⟨u,hu,he⟩ := step c start_mem end_mem zero_lt_one
    linarith only [he,(c.bounds _ hu).2]
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · subst t
    rw [mul_zero,add_zero,sub_self,abs_zero]
    positivity
  obtain ⟨u,hu,he⟩ := step c start_mem ht e
  rw [show graph q b x t - (graph q b x 0 + speed q b x 0*t) =
      (speed q b x u-speed q b x 0)*t by linarith only [he],abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans (local_gap c hu)

theorem unit_bound (hb : 320 ≤ b) :
    accept (-(32/b)) (slope q (x/b)) (height q b x) ≤ hit (graph q b x) (speed q b x) ∧
    hit (graph q b x) (speed q b x) ≤ accept (32/b) (slope q (x/b)) (height q b x) := by
  have he : 16/b ≤ (1:ℝ)/20 := (div_le_iff₀ c.base).mpr (by linarith)
  simpa only [speed,graph,add_zero,show (2:ℝ)*(16/b) = 32/b by ring] using
    comparison (model c) he

end Lumen.CurvedUnits
end
