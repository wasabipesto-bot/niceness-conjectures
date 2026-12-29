import FinalHits
import FineLaw
import PairBounds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Avoid
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Completions
open Lumen.Energy (Words)
open Lumen.Hits (block)
open scoped BigOperators Classical

variable {p R m k r l n j t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}


def alphabet (d : Path p R) (j : ℕ) : Finset ℕ :=
  (univ.filter (fresh d j)).image Fin.val

theorem mem_alphabet (d : Path p R) (j : ℕ) (z : Letter p R) :
    z.val ∈ alphabet d j ↔ fresh d j z := by
  simp [alphabet,Fin.val_inj]

theorem same_alphabet {d e : Path p R} (ha : agree d e j) :
    alphabet d j = alphabet e j := by
  unfold alphabet
  congr 1
  ext z
  simp only [mem_filter,mem_univ,true_and,fresh]
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun hi => by rw [ha i hi]

theorem read_digit (w : DigitWord p R m) (k : ℕ) {i : ℕ} (hi : i < l) :
    Lumen.Narrow.digit (p*R) i (block w k l) = (digit w (k+i)).val := by
  rw [← Lumen.Hits.last_digit]
  exact Lumen.Narrow.earlier (Nat.lt_succ_self i) (by
    unfold Nat.ModEq block
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi),Nat.mod_mod])

theorem fresh_pair (d : Path p R) (j : ℕ) (z : Letter p R) :
    fresh d (j+1) z ↔ fresh d j z ∧ d j ≠ z := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun a ha => h.2 a (by omega)⟩,h.2 j (by omega)⟩
  · rintro ⟨h,e⟩
    refine ⟨h.1,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact h.2 _ lt
    · exact e

theorem read_pair (x : Lower p R r) (w : Words p R m) (k i : ℕ) :
    path x w (2*r+2*k+2*i) = digit w.1 (k+i) ∧
    path x w (2*r+2*k+2*i+1) = digit w.2 (k+i) := by
  rw [show 2*r+2*k+2*i = 2*r+2*(k+i) by omega]
  exact ⟨Lumen.Law.square ..,cube ..⟩

theorem fresh_block (x : Lower p R r) (w : Words p R m) (k : ℕ)
    (z : Letter p R) {i : ℕ} (hi : i ≤ l) :
    fresh (path x w) (2*r+2*k+2*i) z ↔
      z.val ∈ alphabet (path x w) (2*r+2*k) ∧
      z.val ∉ letters (p*R) i (block w.1 k l) ∧
      z.val ∉ letters (p*R) i (block w.2 k l) := by
  induction i with
  | zero => simp [letters,mem_alphabet]
  | succ i ih =>
    have h : i < l := hi
    have e (a : DigitWord p R m) :
        letters (p*R) (i+1) (block a k l) =
          insert (digit a (k+i)).val (letters (p*R) i (block a k l)) := by
      unfold letters
      rw [range_add_one,image_insert,read_digit _ _ h]
    rw [show 2*r+2*k+2*(i+1) = 2*r+2*k+2*i+1+1 by omega, fresh_pair,fresh_pair,
      ih h.le,(read_pair x w k i).1,(read_pair x w k i).2,e,e]
    simp only [mem_insert,Fin.val_inj,not_or]
    grind

theorem legal_block (x : Lower p R r) (w : Words p R m) (k : ℕ)
    (hd : legal (path x w) (2*r+2*k)) {i : ℕ} (hi : i ≤ l) :
    let S := alphabet (path x w) (2*r+2*k)
    let a := block w.1 k l
    let b := block w.2 k l
    legal (path x w) (2*r+2*k+2*i) ↔ good (p*R) i S a ∧ good (p*R) i S b ∧
      ¬Lumen.Narrow.meets (p*R) i a b := by
  dsimp only
  induction i with
  | zero => simp [good,Lumen.Narrow.repeats,Lumen.Narrow.meets,hd]
  | succ i ih =>
    have h : i < l := hi
    rw [show 2*r+2*k+2*(i+1) = 2*r+2*k+2*i+1+1 by omega, legal_succ, legal_succ,
      ih h.le,fresh_pair,(read_pair x w k i).1,(read_pair x w k i).2,
      fresh_block _ _ _ _ h.le, fresh_block _ _ _ _ h.le,next_good,next_good,next_apart,
      read_digit _ _ h,read_digit _ _ h]
    simp only [ne_eq,Fin.val_inj]
    grind

end Lumen.Avoid
end
