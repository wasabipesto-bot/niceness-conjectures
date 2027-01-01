import CUCells

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CurvedUnits
open Real Finset Lumen.Moving Lumen.FirstLevel
open scoped Classical
variable {Y F : ℝ → ℝ} {a y ε x t r v q b A σ : ℝ} {n i K : ℕ}

variable (m : Model Y F a ε)
include m

theorem phase_error :
    |Y (depth (F 0)) - (Y 0+a*depth a)| ≤ 2*ε := by
  have h := m.affine _ (depth_mem m start_mem)
  have hp : 0 ≤ a := by linarith only [m.ref.1]
  have h' : |a*(depth (F 0)-depth a)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) m.ref.2).trans (variation m start_mem)
  rw [abs_le] at h h' ⊢
  constructor <;> linarith

theorem necessary (h : Long Y F) :
    Int.fract (Y 0) ≤ left a + 2*ε ∨ right a - 2*ε ≤ Int.fract (Y 0) := by
  rw [Int.fract,left,right]
  rcases (cases_long m).mp h with h|⟨r,hr,hy,hv⟩
  · exact Or.inl (by linarith only [h,(abs_le.mp (phase_error m)).1])
  have he := (abs_le.mp (variation m hr)).1
  have hp : 0 ≤ a := by linarith only [m.ref.1]
  have he' : 0 ≤ ε := (abs_nonneg _).trans (variation m hr)
  have hlo : r ≤ 1-depth a+ε := by linarith only [he,hv]
  right
  linarith only [hy,(abs_le.mp (m.affine _ hr)).2,mul_le_mul_of_nonneg_left hlo hp,
    mul_le_of_le_one_left he' m.ref.2]

theorem sufficient (he : ε ≤ 1/20) (h :
    Int.fract (Y 0) ≤ left a + -(2*ε) ∨ right a - -(2*ε) ≤ Int.fract (Y 0)) :
    Long Y F := by
  rw [Int.fract,left,right] at h
  apply (cases_long m).mpr
  rcases h with h|h
  · exact Or.inl (by linarith only [h,(abs_le.mp (phase_error m)).2])
  let t := 1-depth a-ε
  have hp : 0 ≤ ε := (abs_nonneg _).trans (variation m start_mem)
  have ht : t ∈ unit := by
    obtain ⟨hl,hu⟩ := width m.ref
    unfold t
    exact ⟨by linarith,by linarith⟩
  have hx : (⌊Y 0⌋:ℝ)+1 ≤ Y t := by
    have hf := (abs_le.mp (m.affine _ ht)).1
    unfold t at hf ⊢
    linarith only [h,hf,mul_le_of_le_one_left hp m.ref.2]
  obtain ⟨r,hr,hy⟩ := intermediate_value_Icc ht.1
    (m.cont.mono (Set.Icc_subset_Icc le_rfl ht.2))
    (show (⌊Y 0⌋:ℝ)+1 ∈ Set.Icc (Y 0) (Y t) from ⟨(Int.lt_floor_add_one _).le,hx⟩)
  have hr' : r ∈ unit := ⟨hr.1,hr.2.trans ht.2⟩
  refine Or.inr ⟨r,hr',hy,?_⟩
  have hi : r ≤ 1-depth a-ε := hr.2
  linarith only [hi,(abs_le.mp (variation m hr')).2]

theorem comparison (he : ε ≤ 1/20) :
    accept (-(2*ε)) a (Y 0) ≤ hit Y F ∧ hit Y F ≤ accept (2*ε) a (Y 0) := by
  unfold accept hit
  by_cases h : Long Y F
  · rw [ite_eq_left h,ite_eq_left (necessary m h)]
    split <;> norm_num
  rw [ite_eq_right h,ite_eq_right (mt (sufficient m he) h)]
  split <;> norm_num

end Lumen.CurvedUnits
end
