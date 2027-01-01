import MTRobust

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CurvedUnits
open Real Finset Lumen.Moving Lumen.FirstLevel
open scoped Classical
variable {Y F : ℝ → ℝ} {a y ε x t r v q b A σ : ℝ} {n i K : ℕ}

def unit : Set ℝ := Set.Icc 0 1

structure Model (Y F : ℝ → ℝ) (a ε : ℝ) : Prop where
  cont : ContinuousOn Y unit
  grows : StrictMonoOn Y unit
  span : Y 1 ≤ Y 0+1
  slopes : ∀ t ∈ unit, 2/3 ≤ F t ∧ F t ≤ 1
  ref : 2/3 ≤ a ∧ a ≤ 1
  drift : ∀ t ∈ unit, |F t-a| ≤ ε
  affine : ∀ t ∈ unit, |Y t-(Y 0+a*t)| ≤ ε

/-- The next d(F r) units from a genuine left endpoint stay in one slow cell. -/
def Long (Y F : ℝ → ℝ) : Prop :=
  ∃ r ∈ unit, (r = 0 ∨ Y r = (⌊Y r⌋:ℝ)) ∧ r + depth (F r) ≤ 1 ∧
    ∀ t ∈ Set.Ico r (r+depth (F r)), ⌊Y t⌋ = ⌊Y r⌋

def hit (Y F : ℝ → ℝ) : ℝ := if Long Y F then 1 else 0

theorem start_mem : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
theorem end_mem : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩

theorem width (ha : 2/3 ≤ a ∧ a ≤ 1) : 61/100 ≤ depth a ∧ depth a ≤ 19/25 := by
  have h : 0 < a := by linarith only [ha.1]
  unfold depth
  constructor <;> field_simp <;> linarith only [ha.1,ha.2]

theorem depth_gap (ha : 2/3 ≤ a ∧ a ≤ 1) (hv : 2/3 ≤ v ∧ v ≤ 1)
    (he : |v-a| ≤ ε) : |depth v-depth a| ≤ ε := by
  have hp : 0 < a := by linarith only [ha.1]
  have hq : 0 < v := by linarith only [hv.1]
  have hd : 3/10 ≤ v*a := by
    have hx := mul_le_mul hv.1 ha.1 (by norm_num) hq.le
    linarith
  have hh : depth v-depth a = 3/10/(v*a)*(a-v) := by
    unfold depth
    field_simp
    ring
  rw [hh,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3/10/(v*a)),abs_sub_comm a v]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr hd)).trans he

variable (m : Model Y F a ε)
include m

theorem depth_mem (ht : t ∈ unit) : depth (F t) ∈ unit := by
  obtain ⟨hl,hu⟩ := width (m.slopes _ ht)
  exact ⟨by linarith,by linarith⟩

theorem variation (ht : t ∈ unit) : |depth (F t)-depth a| ≤ ε :=
  depth_gap m.ref (m.slopes _ ht) (m.drift _ ht)

end Lumen.CurvedUnits
end
