import UniformTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Indexed
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open Lumen.Absolute (ChargeBound)
open scoped BigOperators Classical

variable {p R j s n i l t : ℕ} [NeZero p] [NeZero R]

/-- A bin freezes at t. Unit total mass makes its weighted centre exactly λ_(j ⊓ t). -/
def bin (p R : ℕ) [NeZero R] (c : Fin R) (t : ℕ) : Test p R :=
  uniform (binSet p R c) (fun _ => True) (fun x (_ : Fin 1) => x) t true

theorem bin_value (d : Path p R) (c : Fin R) (t j : ℕ) :
    value (bin p R c t) j d = (#(spare d (2*min j t) c) : ℝ) / p := by
  unfold bin
  rw [read_value, size_bin]
  unfold spare
  congr 3
  ext x
  simp

theorem bin_center (c : Fin R) (t j : ℕ) :
    center j (bin p R c t) = density (p*R) (min j t) := by
  change (∑ a, weight (binSet p R c) (fun _ => True) a) *
    (∏ _q : Fin 1, density (p*R) (min j t)) = _
  rw [mass]
  simp [size_bin, NeZero.ne p]

theorem bin_mass (c : Fin R) (t : ℕ) : ChargeBound (bin p R c t) 1 := by
  unfold bin
  have h : (binSet p R c).Nonempty := card_pos.mp (by rw [size_bin]; exact NeZero.pos p)
  refine (Nat.cast_one (R := ℝ)) ▸ counted (binSet p R c) (fun _ => True)
    (fun x (_ : Fin 1) => x) t true (c := 1) h ?_
  intro q y
  rw [size_bin]
  apply Nat.mul_le_mul_right
  apply card_le_one.mpr
  intro x hx z hz
  simp only [mem_filter] at hx hz
  exact hx.2.2.symm.trans hz.2.2

omit [NeZero p] in
theorem bin_distinct (c : Fin R) (t : ℕ) : Tuple.distinct (bin p R c t) := by
  unfold bin
  apply distinct
  exact fun _ _ _ _ _ => Subsingleton.elim _ _

end Lumen.Indexed
end
