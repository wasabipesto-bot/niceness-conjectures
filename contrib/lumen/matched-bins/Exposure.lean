import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Matched
open Finset

variable {α : Type*}

/-- Elementary outcomes whose sample contains the specified letters. -/
def containing (Ω : Finset α) (W : α → Finset ℕ) (D : Finset ℕ) :=
  Ω.filter fun w => D ⊆ W w

/-- A fixed-size sample with exchangeable unused letters, allowing multiplicities. -/
structure Sample (Ω : Finset α) (W : α → Finset ℕ) (C : Finset ℕ) (k : ℕ) : Prop where
  size : k ≤ C.card
  fixed : ∀ w ∈ Ω, W w ⊆ C ∧ (W w).card = k
  exchange : ∀ D ⊆ C, ∀ x ∈ C \ D, ∀ y ∈ C \ D,
    (containing Ω W (insert x D)).card = (containing Ω W (insert y D)).card

theorem incidences (Ω : Finset α) (W : α → Finset ℕ) (B D : Finset ℕ) :
    ∑ x ∈ B \ D, (containing Ω W (insert x D)).card =
    ∑ w ∈ containing Ω W D, ((B ∩ W w) \ D).card := by
  have step (x : ℕ) : containing Ω W (insert x D) =
      (containing Ω W D).filter fun w => x ∈ W w := by
    ext w
    simp [containing, insert_subset_iff, and_left_comm, and_assoc, and_comm]
  simp_rw [step,card_filter (fun w => _ ∈ W w)]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← card_filter]
  congr 1
  ext x
  simp [and_assoc,and_comm,and_left_comm]

variable {Ω : Finset α} {W : α → Finset ℕ} {B C D : Finset ℕ} {k r x : ℕ}

theorem card_product_sum {β : Type*} (S : Finset β) (v : ℕ) : S.card * v = ∑ _ ∈ S, v := by simp

theorem next_letter (law : Sample Ω W C k) (hd : D ⊆ C) (hx : x ∈ C \ D) :
    (C.card - D.card) * (containing Ω W (insert x D)).card =
    (containing Ω W D).card * (k - D.card) := by
  rw [← card_sdiff_of_subset hd, card_product_sum]
  calc
    _ = ∑ y ∈ C \ D, (containing Ω W (insert y D)).card :=
      sum_congr rfl fun y hy => law.exchange D hd x hx y hy
    _ = _ := by
      rw [incidences,card_product_sum]
      apply sum_congr rfl
      intro w hw
      obtain ⟨h,h'⟩ := mem_filter.mp hw
      rw [inter_eq_right.mpr (law.fixed w h).1,card_sdiff_of_subset h',(law.fixed w h).2]

theorem extension (law : Sample Ω W C k) (density : 1000*k ≤ r*C.card)
    (hr : r ≤ 1000) (hd : D ⊆ C) (hx : x ∈ C \ D) :
    1000 * (containing Ω W (insert x D)).card ≤ r * (containing Ω W D).card := by
  have hpos := card_pos.mpr ⟨x,hx⟩
  rw [card_sdiff_of_subset hd] at hpos
  have h : 1000*(k-D.card) ≤ r*(C.card-D.card) := by
    by_cases hk : D.card ≤ k
    · rw [Nat.mul_sub, Nat.mul_sub]
      have hl := Nat.mul_le_mul_right D.card hr
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ D.card)]
      simp
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [mul_left_comm, next_letter law hd hx]
  calc
    _ = (containing Ω W D).card * (1000*(k-D.card)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (by ring)

end Lumen.Matched
