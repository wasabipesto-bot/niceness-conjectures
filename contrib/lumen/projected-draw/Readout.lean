import PathMass
import Bridge

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R n m r : ℕ} [NeZero p] [NeZero R]

def part (d : Path p R) (i n : ℕ) (a : Fin n) := d (i+a.val)

def clear (d : Path p R) (i n : ℕ) :=
  ∀ j < n, d (i+j) ≠ 0 ∧ ∀ a < j, d (i+a) ≠ d (i+j)

theorem clear_ok (d : Path p R) (i n : ℕ) :
    clear d i n ↔ ok ({0} : Finset (Letter p R)) (part d i n) := by
  simp only [ok, mem_singleton, part]
  constructor
  · intro h
    refine ⟨fun a b he => Fin.ext ?_, fun a => (h a.val a.isLt).1⟩
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · exact False.elim ((h b.val b.isLt).2 _ hab he)
    · exact hab
    · exact False.elim ((h a.val a.isLt).2 _ hab he.symm)
  · rintro ⟨inj, nz⟩ j hj
    refine ⟨nz ⟨j,hj⟩, fun a ha he => ?_⟩
    have heq := inj (a₁ := ⟨a,ha.trans hj⟩) (a₂ := ⟨j,hj⟩) he
    exact ha.ne (congrArg Fin.val heq)

theorem pieces (d : Path p R) (n m : ℕ) :
    legal d (n+m) ↔ ok {0} (part d 0 n) ∧ ok {0} (part d n m) ∧
      apart (part d 0 n) (part d n m) := by
  rw [← clear_ok, ← clear_ok]
  simp only [clear, apart, part, zero_add]
  constructor
  · intro h
    refine ⟨fun j hj => h j (by omega), fun j hj => ⟨(h (n+j) (by omega)).1,
      fun a ha => (h (n+j) (by omega)).2 (n+a) (by omega)⟩, ?_⟩
    intro a b
    exact (h (n+b.val) (by omega)).2 a.val (by omega)
  · rintro ⟨hl, hr, h⟩ j hj
    by_cases h' : j < n
    · exact hl j h'
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ j)
    refine ⟨(hr b (by omega)).1, fun a ha => ?_⟩
    by_cases h'' : a < n
    · exact h ⟨a,h''⟩ ⟨b,by omega⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ a)
    exact (hr b (by omega)).2 a (by omega)

omit [NeZero p] in
theorem count_part (d : Path p R) (i n : ℕ) (c : Fin R) :
    count (offset p R) (part d i n) c =
      ∑ j ∈ range n, if offset p R (d (i+j)) = c then 1 else (0:ℕ) := by
  unfold count
  rw [card_filter, sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro a ha
  simp [mem_range.mp ha, part]
  rfl

theorem read_mass (d : Path p R) (r m : ℕ) :
    mass d (2*r+2*m) = paired p R ∅ (part d 0 (2*r)) (part d (2*r) (2*m)) := by
  simp only [mass, pieces, paired, score, weights, count_part, used, sum_range_add,
    zero_add, insert_empty_eq]

abbrev Lower (p R r : ℕ) := Fin (2*r) → Letter p R
abbrev DigitWord (p R m : ℕ) := ZMod ((p*R)^m)

def digit (w : DigitWord p R m) (k : ℕ) : Letter p R :=
  ⟨w.val / (p*R)^k % (p*R), Nat.mod_lt _ (NeZero.pos _)⟩

def path (x : Lower p R r) (w : Words p R m) (j : ℕ) : Letter p R :=
  if h : j < 2*r then x ⟨j,h⟩ else
    digit (if (j-2*r)%2 = 0 then w.1 else w.2) ((j-2*r)/2)

theorem complete (x : Lower p R r) (w : Words p R m) :
    mass (path x w) (2*r+2*m) = paired p R ∅ x (high p R m w) := by
  have hl : part (path x w) 0 (2*r) = x := by
    funext j
    simp [part, path, j.isLt]
  have hh : part (path x w) (2*r) (2*m) = high p R m w := by
    funext j
    simp only [part, path, dite_eq_right (show ¬ 2*r+j.val < 2*r by omega),
      Nat.add_sub_cancel_left, high, digits, digit]
    split <;> rfl
  rw [read_mass, hl, hh]

end Lumen.Law
end
