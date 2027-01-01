import FLCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Real Lumen.KL Lumen.FirstLevel Lumen.PhaseIntervals
open scoped Classical
variable {n K T i j k r s : ℕ} {q A b E t z : ℝ} {x θ a : ℕ → ℝ} {S : Finset ℕ}

def Trend (n : ℕ) (f : ℕ → ℝ) :=
  MonotoneOn f (↑(range n) : Set ℕ) ∨ AntitoneOn f (↑(range n) : Set ℕ)

def bin (K : ℕ) (y : ℝ) := ⌊y*K⌋₊

theorem bin_mono (K : ℕ) : Monotone (bin K) := by
  intro y z hy
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ K))

theorem bin_range (hy : t ≤ 1) (K : ℕ) : bin K t ∈ range (K+1) := by
  apply mem_range.mpr
  exact Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hy))

theorem sandwich (hK : 0 < K) (ht : 0 ≤ t) (hu : t ≤ 1) (he : bin K t = k) :
    (k:ℝ)/K ≤ t ∧ t ≤ min 1 ((k:ℝ)/K+1/K) := by
  subst k
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  rw [bin,div_le_iff₀ hp,← add_div]
  exact ⟨Nat.floor_le (by positivity),le_min hu
    ((le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le)⟩

theorem consecutive (h : Trend n θ) (K k : ℕ) :
    ∃ u v, u ≤ v ∧ v ≤ n ∧ (range n).filter (fun i => bin K (θ i) = k) = Ico u v := by
  let F := (range n).filter (fun i => bin K (θ i) = k)
  by_cases hn : F.Nonempty
  · let u := F.min' hn
    let w := F.max' hn
    have hu : u ∈ F := F.min'_mem hn
    have hw : w ∈ F := F.max'_mem hn
    obtain ⟨hu',he⟩ := mem_filter.mp hu
    obtain ⟨hw',hf⟩ := mem_filter.mp hw
    have hw'' := mem_range.mp hw'
    refine ⟨u,w+1,Nat.le_succ_of_le (F.le_max' u hu),hw'',?_⟩
    ext i
    constructor
    · intro hi
      exact mem_Ico.mpr ⟨F.min'_le i hi,Nat.lt_succ_of_le (F.le_max' i hi)⟩
    intro hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have h' : i ≤ w := Nat.le_of_lt_succ hr
    have hi' : i ∈ range n := mem_range.mpr (h'.trans_lt hw'')
    refine mem_filter.mpr ⟨hi',?_⟩
    rcases h with h|h
    · exact le_antisymm ((bin_mono K (h hi' hw' h')).trans_eq hf)
        (he.symm.trans_le (bin_mono K (h hu' hi' hl)))
    exact le_antisymm ((bin_mono K (h hu' hi' hl)).trans_eq he)
      (hf.symm.trans_le (bin_mono K (h hi' hw' h')))
  exact ⟨0,0,le_rfl,Nat.zero_le _,by rw [Ico_self]; exact not_nonempty_iff_eq_empty.mp hn⟩

end Lumen.Moving
end
