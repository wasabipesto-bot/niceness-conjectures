import CUModel

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CurvedUnits
open Real Finset Lumen.Moving Lumen.FirstLevel
open scoped Classical
variable {Y F : ℝ → ℝ} {a y ε x t r v q b A σ : ℝ} {n i K : ℕ}

variable (m : Model Y F a ε)
include m

theorem floors (hr : r ∈ unit) (hv : r < v) (hu : v ≤ 1) :
    (∀ t ∈ Set.Ico r v, ⌊Y t⌋ = ⌊Y r⌋) ↔ Y v ≤ (⌊Y r⌋:ℝ)+1 := by
  have hi : Set.Ico r v ⊆ unit := fun _ ht =>
    ⟨hr.1.trans ht.1,ht.2.le.trans hu⟩
  constructor
  · intro hf
    have hc : IsClosed {t | t ∈ unit ∧ Y t ≤ (⌊Y r⌋:ℝ)+1} :=
      isClosed_Icc.isClosed_le m.cont continuousOn_const
    have hs : Set.Ico r v ⊆ {t | t ∈ unit ∧ Y t ≤ (⌊Y r⌋:ℝ)+1} := by
      intro t ht
      refine ⟨hi ht,?_⟩
      rw [← hf t ht]
      exact (Int.lt_floor_add_one _).le
    have he := closure_minimal hs hc
    rw [closure_Ico hv.ne] at he
    exact (he (show v ∈ Set.Icc r v from ⟨hv.le,le_rfl⟩)).2
  intro hf t ht
  exact Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans (m.grows.monotoneOn hr (hi ht) ht.1),
    (m.grows (hi ht) ⟨hr.1.trans hv.le,hu⟩ ht.2).trans_le hf⟩

theorem cases_long : Long Y F ↔
    Y (depth (F 0)) ≤ (⌊Y 0⌋:ℝ)+1 ∨
    ∃ r ∈ unit, Y r = (⌊Y 0⌋:ℝ)+1 ∧ r + depth (F r) ≤ 1 := by
  have pos (r : ℝ) (hr : r ∈ unit) : r < r+depth (F r) := by
    linarith only [(width (m.slopes _ hr)).1]
  constructor
  · rintro ⟨r,hr,h,hv,hf⟩
    rcases h with rfl|he
    · left
      simpa only [zero_add] using (floors m hr (pos _ hr) hv).mp hf
    by_cases hz : r = 0
    · subst r
      left
      simpa only [zero_add] using (floors m hr (pos _ hr) hv).mp hf
    have hl : (⌊Y 0⌋:ℝ) < (⌊Y r⌋:ℝ) := by
      rw [← he]
      exact (Int.floor_le (Y 0)).trans_lt (m.grows start_mem hr (lt_of_le_of_ne hr.1 (Ne.symm hz)))
    have hu : (⌊Y r⌋:ℝ) < (⌊Y 0⌋:ℝ)+2 := by
      linarith only [m.grows.monotoneOn hr end_mem hr.2,he,m.span,Int.lt_floor_add_one (Y 0)]
    have h1 : ⌊Y 0⌋ < ⌊Y r⌋ := by exact_mod_cast hl
    have h2 : ⌊Y r⌋ < ⌊Y 0⌋+2 := by exact_mod_cast hu
    have he' : (⌊Y r⌋:ℝ) = (⌊Y 0⌋:ℝ)+1 :=
      by exact_mod_cast (show ⌊Y r⌋ = ⌊Y 0⌋+1 by omega)
    exact Or.inr ⟨r,hr,he.trans he',hv⟩
  rintro (h|⟨r,hr,he,hv⟩)
  · have hv : 0+depth (F 0) ≤ 1 := by rw [zero_add]; exact (depth_mem m start_mem).2
    exact ⟨0,start_mem,Or.inl rfl,hv,(floors m start_mem (pos _ start_mem) hv).mpr
      (by rwa [zero_add])⟩
  have hfloor : Y r = (⌊Y r⌋:ℝ) := by
    rw [he,Int.floor_add_one,Int.floor_intCast,Int.cast_add,Int.cast_one]
  refine ⟨r,hr,Or.inr hfloor,hv,(floors m hr (pos _ hr) hv).mpr ?_⟩
  have hd : r+depth (F r) ∈ unit := ⟨hr.1.trans (pos r hr).le,hv⟩
  linarith only [m.grows.monotoneOn hd end_mem hv,he,hfloor,m.span,Int.lt_floor_add_one (Y 0)]

end Lumen.CurvedUnits
end
