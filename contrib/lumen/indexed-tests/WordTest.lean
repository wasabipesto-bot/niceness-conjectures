import UniformTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Indexed
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Lumen.Absolute (ChargeBound)
open scoped BigOperators Classical

variable {p R j s n i l t : ℕ} [NeZero p] [NeZero R]

open Lumen.Narrow (words repeats digit Windows)

def letters (p R n : ℕ) [NeZero p] [NeZero R] (x : ℕ) (q : Fin n) : Letter p R :=
  ⟨digit (p*R) q x, Nat.mod_lt _ (Nat.mul_pos (NeZero.pos p) (NeZero.pos R))⟩

/-- Ordinary centre in both residue families. Repeated words receive zero weight. -/
def word (p R n E C s : ℕ) [NeZero p] [NeZero R] : Test p R :=
  uniform (words p R n E C) (fun x => ¬repeats (p*R) n x) (letters p R n) s false

theorem word_value (d : Path p R) (n E C : ℕ) (hj : j ≤ s) :
    value (word p R n E C s) j d =
      ((words p R n E C).filter
        (Completions.good (p*R) n (Avoid.alphabet d (2*j)))).card / (#(words p R n E C) : ℝ) := by
  unfold word
  rw [read_value, min_eq_left hj]
  congr 3
  ext x
  simp only [mem_filter, Completions.good, and_congr_right_iff]
  intro _
  constructor
  · exact fun h => ⟨fun q hq =>
      (Avoid.mem_alphabet d _ (letters p R n x ⟨q,hq⟩)).mpr (h.2 _),h.1⟩
  · exact fun h => ⟨h.2,fun q =>
      (Avoid.mem_alphabet d _ (letters p R n x q)).mp (h.1 q q.isLt)⟩

theorem word_center (n E C s j : ℕ) :
    center j (word p R n E C s) = density (p*R) j ^ n := rfl

theorem word_distinct (n E C s : ℕ) : Tuple.distinct (word p R n E C s) := by
  unfold word
  apply distinct
  intro x hx a b he
  have he' : digit (p*R) a x = digit (p*R) b x := congrArg Fin.val he
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · exact hx ⟨a,b,h,b.isLt,he'⟩
  · exact hx ⟨b,a,h,a.isLt,he'.symm⟩

theorem word_mass {E C c : ℕ} (s : ℕ) (hn : (words p R n E C).Nonempty)
    (h : Narrow.Tests p (p*R) n c (words p R n E C)) :
    ChargeBound (word p R n E C s) c := by
  unfold word
  apply counted _ _ _ _ _ hn
  intro q y
  refine h.atom q q.isLt y.val _ ?_ ?_
  · intro x hx
    simp only [mem_filter] at hx
    exact hx.1
  intro x hx
  simp only [mem_filter] at hx
  exact congrArg Fin.val hx.2.2.symm

/-- A representative suffices even for an unreduced query C. -/
theorem reduce (p R n E C : ℕ) :
    words p R n E (C % (R^n*E)) = words p R n E C := by
  unfold Narrow.words Narrow.band
  apply filter_congr
  intro x _
  simp [Nat.ModEq]

end Lumen.Indexed
end
