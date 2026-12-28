import Choices

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R n m k : ℕ} [NeZero p] [NeZero R]

def spare (d : Path p R) (n : ℕ) (c : Fin R) :=
  (binSet p R c).filter (fresh d n)

theorem legal_inj {d : Path p R} (h : legal d n) :
    Set.InjOn d (↑(range n) : Set ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hl | hl | hl
  · exact False.elim ((h j (mem_range.mp hj)).2 i hl he)
  · exact hl
  · exact False.elim ((h i (mem_range.mp hi)).2 j hl he.symm)

theorem before (c : Fin R) : #((binSet p R c).erase 0) = available p R c := by
  have hz : (0 : Letter p R) ∈ binSet p R c ↔ c = 0 := by
    have he : offset p R 0 = 0 := by apply Fin.ext; simp [offset]
    simp [binSet, he, eq_comm]
  by_cases he : c = 0
  · rw [card_erase_of_mem (hz.mpr he), size_bin, available, ite_eq_left he]
  · rw [erase_eq_of_notMem (mt hz.mp he), size_bin, available, ite_eq_right he]

theorem remaining {d : Path p R} (h : legal d n) (c : Fin R) :
    #(spare d n c) = available p R c - used d n c := by
  let s := (range n).filter (fun j => offset p R (d j) = c)
  have hs : s ⊆ range n := filter_subset _ _
  have hi : (s.image d) ⊆ (binSet p R c).erase 0 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(h a (mem_range.mp (hs ha))).1,
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩⟩
  have he : spare d n c = (binSet p R c).erase 0 \ s.image d := by
    ext x
    simp only [spare, mem_filter, fresh, mem_sdiff, mem_erase, mem_image, s, mem_range]
    constructor
    · rintro ⟨hb,hz,hx⟩
      exact ⟨⟨hz,hb⟩, fun ⟨i,hi,he⟩ => hx i hi.1 he⟩
    · rintro ⟨⟨hz,hb⟩,hn⟩
      refine ⟨hb,hz,fun i hi he => hn ⟨i,⟨hi,?_⟩,he⟩⟩
      rw [he]
      exact (mem_filter.mp hb).2
  rw [he, card_sdiff_of_subset hi, before, card_image_of_injOn
    ((legal_inj h).mono (show (s : Set ℕ) ⊆ ↑(range n) from hs))]
  simp only [s, used, card_filter]

/-- Single-letter probabilities for the uniform reference draw reweighted by odds. -/
theorem probability {d : Path p R} (hd : legal d n) (w : DigitWord p R m)
    (hk : k < m) (a : Fin p) :
    let x := digit (shift w k a.val) k
    let c := offset p R (digit w k)
    odds d n x / p = if x ∈ spare d n c ∧ used d n c < p/2
      then 1 / (#(spare d n c) : ℝ) else 0 := by
  dsimp only
  have h := same_bin w hk a.val
  have hb : digit (shift w k a.val) k ∈ binSet p R (offset p R (digit w k)) :=
    mem_filter.mpr ⟨mem_univ _, h⟩
  simp only [odds, h, factor, spare, mem_filter, hb, true_and]
  rw [show (binSet p R (offset p R (digit w k))).filter (fresh d n) =
    spare d n (offset p R (digit w k)) from rfl, remaining hd]
  have hp := NeZero.pos p
  split_ifs <;> first | (exfalso; tauto) | (simp; done) |
    (rw [div_right_comm, div_self (by positivity : (p : ℝ) ≠ 0)])

end Lumen.Law
end
