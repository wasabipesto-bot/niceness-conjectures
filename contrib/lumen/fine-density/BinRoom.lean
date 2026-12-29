import Across

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Fine
open Lumen.Bins (offset available)
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n j t i : ℕ} [NeZero p] [NeZero R]
variable {d : Path p R} {u D : ℝ}

/-- Bin tests at letter j. The budget t counts individual letters. -/
structure Balanced (d : Path p R) (j t : ℕ) (u D : ℝ) : Prop where
  start : legal d j
  lo : 3/4 ≤ u
  hi : u ≤ 1
  error : D ≤ 1/10
  budget : 20*t ≤ 3*p
  bins : ∀ c, |(#(spare d j c) : ℝ) / p - u| ≤ D

theorem move {e : Path p R} (h : Balanced d j t u D) (ha : agree e d j) :
    Balanced e j t u D := by
  have he := (legal_eq ha).mpr h.start
  refine ⟨he,h.lo,h.hi,h.error,h.budget,fun c => ?_⟩
  rw [remaining he,used_eq ha,← remaining h.start]
  exact h.bins c

theorem error_nonneg (h : Balanced d j t u D) : 0 ≤ D :=
  (abs_nonneg _).trans (h.bins 0)

omit [NeZero p] in
theorem used_mono (d : Path p R) (j i : ℕ) (c : Fin R) :
    used d j c ≤ used d (j+i) c := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Nat.add_succ,next_count]
    omega

/-- Before checking legality of the extension, use the nominal count.
    On legal histories this is exactly the number of spares. -/
def quota (d : Path p R) (a : ℕ) (c : Fin R) := available p R c - used d a c

theorem fraction (h : Balanced d j t u D) (hi : i ≤ t) (c : Fin R) :
    1/2 ≤ (quota d (j+i) c : ℝ) / p ∧
    |(quota d (j+i) c : ℝ) / p - u| ≤ D + (t:ℝ)/p := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hg := growth d (show j ≤ j+i by omega) c
  have hm := used_mono d j i c
  have a : quota d (j+i) c ≤ #(spare d j c) := by
    rw [remaining h.start]
    unfold quota
    omega
  have b : #(spare d j c) ≤ quota d (j+i) c + t := by
    rw [remaining h.start]
    unfold quota
    omega
  have e : (t:ℝ)/p ≤ 3/20 := by
    have hb : (20:ℝ)*t ≤ 3*p := by exact_mod_cast h.budget
    rw [div_le_iff₀ hp]
    linarith
  have a' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr a) hp.le
  have b' := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr b) hp.le
  rw [Nat.cast_add, add_div] at b'
  have ⟨hl,hu⟩ := abs_le.mp (h.bins c)
  have ht : 0 ≤ (t:ℝ) / p := by positivity
  exact ⟨by linarith [h.lo,h.error], abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem half (h : Balanced d j t u D) (hi : i ≤ t) (c : Fin R) :
    p ≤ 2 * quota d (j+i) c := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have a := (le_div_iff₀ hp).mp (fraction h hi c).1
  have b : (p:ℝ) ≤ 2 * quota d (j+i) c := by linarith
  exact_mod_cast b

theorem no_cap (h : Balanced d j t u D) (hi : i ≤ t) : under d (j+i) := by
  intro c
  have hh := half h hi c
  have := NeZero.pos p
  unfold quota available at hh
  split at hh <;> omega

theorem ample (h : Balanced d j t u D) : room d j t := by
  refine ⟨h.start,fun c => ?_⟩
  have hh := half h (Nat.zero_le t) c
  have := NeZero.pos p
  have := h.budget
  rw [Nat.add_zero] at hh
  unfold quota at hh
  omega

end Lumen.Fine
end
