import IndexedFamily

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Indexed
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Lumen.Absolute (ChargeBound)
open scoped BigOperators Classical

variable {p R j s n i l t : ℕ} [NeZero p] [NeZero R]

variable {M : ℝ}

/-- Inputs for one slot at the step i to i+1. -/
structure Ready (z : Test p R) (n i : ℕ) (M : ℝ) : Prop where
  charge : ChargeBound z M
  size : z.arity ≤ n
  separate : Tuple.distinct z
  deadlines : Tuple.aligned z i

theorem word_ready (hc : p.Coprime R) (hw : Narrow.Windows p R n l t)
    (hi : i < s) (hm : 4 ≤ M) {E : ℕ} (hE : E = 1 ∨ E = R) (C : ℕ) :
    Ready (word p R n E C s) n i M := by
  refine ⟨?_,le_rfl,word_distinct _ _ _ _,fun _ _ => hi⟩
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  rcases hE with h|h <;> subst E
  · have hn : (Narrow.words p R n 1 C).Nonempty := by
      rw [← card_pos, Narrow.ordinary _ _ _ _ hr]
      positivity
    exact compare (word_mass s hn (Narrow.ordinary_tests n C hp hr hc.symm))
      (by norm_num; linarith)
  · exact compare (word_mass s (Narrow.nonempty_narrow C hr hw)
      (Narrow.narrow_tests C hp hr hc.symm hw)) (by norm_num; exact hm)

theorem inputs (extra : Extras p R) (hc : p.Coprime R) (hw : Narrow.Windows p R n l t)
    (hn : 1 ≤ n) (hi : i < s) (hm : 4 ≤ M)
    (hx : ∀ a, Ready (extra a) n i M) (a : Index p R n s) :
    Ready (family n s extra a) n i M := by
  rcases a with ⟨c,u⟩|a|a|a
  · exact ⟨compare (bin_mass c u) (by linarith),hn,bin_distinct c u,by
      intro h
      exact Bool.noConfusion (show true = false from h)⟩
  · exact word_ready hc hw hi hm (Or.inl rfl) a
  · exact word_ready hc hw hi hm (Or.inr rfl) a
  · exact hx a

/-- A vacant extra slot has zero value and zero centre; it uses the weighted convention. -/
def vacant (p R : ℕ) : Test p R where
  arity := 0
  atoms := 0
  w := fun _ => 0
  pos := fun _ => le_rfl
  sub := by simp
  digits := fun a => Fin.elim0 a
  due := fun _ => 0
  weightedCenter := true

theorem vacant_dev (j : ℕ) (d : Path p R) : dev (vacant p R) j d = 0 := by
  simp [dev, Moving.value, center, vacant]

omit [NeZero p] [NeZero R] in
theorem vacant_ready (n i : ℕ) (hm : 0 ≤ M) : Ready (vacant p R) n i M :=
  ⟨⟨hm,fun q => Fin.elim0 q⟩,Nat.zero_le _,fun a => Fin.elim0 a,fun _ q => Fin.elim0 q⟩

end Lumen.Indexed
end
