import Exposure

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Matched
open Finset

variable {α : Type*} {Ω F : Finset α} {W : α → Finset ℕ}
    {B C D : Finset ℕ} {k r d t : ℕ}

/-- An upper tail for any event on which at least t more letters can
always be exposed, at a cost of at least d per step in units of 1/1000. -/
theorem expose (law : Sample Ω W C k) (density : 1000*k ≤ r*C.card)
    (hr : r ≤ 1000) (hB : B ⊆ C) (hd : 0 < d)
    (gap : 200*(r*B.card) ≤ 199*d) (hF : F ⊆ Ω)
    (hD : D ⊆ B) (hits : ∀ w ∈ F, d + 1000*(D.card+t) ≤ 1000*(B ∩ W w).card) :
    (containing F W D).card * 200^t ≤ (containing Ω W D).card * 199^t := by
  induction t generalizing D with
  | zero =>
    simp only [pow_zero,mul_one]
    exact card_le_card (filter_subset_filter _ hF)
  | succ t ih =>
    let U := fun (S : Finset α) (x : ℕ) => (containing S W (insert x D)).card
    have lo : (containing F W D).card * d ≤ 1000 * ∑ x ∈ B \ D, U F x := by
      unfold U
      rw [incidences,mul_sum]
      have hc : (containing F W D).card * d = ∑ _ ∈ containing F W D, d := by simp
      rw [hc]
      refine sum_le_sum fun w hw => ?_
      have h := hits w (mem_filter.mp hw).1
      have e := card_sdiff_add_card_inter (B ∩ W w) D
      have f := card_le_card (inter_subset_right (s₁ := B ∩ W w) (s₂ := D))
      omega
    have hi : 1000 * ∑ x ∈ B \ D, U Ω x ≤ r * B.card * (containing Ω W D).card := by
      rw [mul_sum]
      calc
        _ ≤ ∑ _ ∈ B \ D, r * (containing Ω W D).card := by
          refine sum_le_sum fun x hx => extension law density hr (hD.trans hB) ?_
          exact mem_sdiff.mpr ⟨hB (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
        _ = (B \ D).card * (r * (containing Ω W D).card) := by simp
        _ ≤ _ := (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)).trans_eq (by ring)
    have step : (∑ x ∈ B \ D, U F x) * 200^t ≤ (∑ x ∈ B \ D, U Ω x) * 199^t := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun x hx => ih (insert_subset (mem_sdiff.mp hx).1 hD) ?_
      intro w hw
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2]
      have h := hits w hw
      omega
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      _ = ((containing F W D).card * d) * (200^t * 200) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ lo
      _ = (1000*200)*((∑ x ∈ B \ D, U F x)*200^t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ step
      _ = (1000 * ∑ x ∈ B \ D, U Ω x) * (200*199^t) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
      _ = (200*(r*B.card)) * ((containing Ω W D).card * 199^t) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ gap
      _ = _ := by rw [pow_succ]; ring

theorem tail (law : Sample Ω W C k) (density : 1000*k ≤ r*C.card)
    (hr : r ≤ 1000) (hB : B ⊆ C) (hd : 0 < d)
    (gap : 200*(r*B.card) ≤ 199*d) (hF : F ⊆ Ω)
    (hits : ∀ w ∈ F, d + 1000*t ≤ 1000*(B ∩ W w).card) :
    F.card * 200^t ≤ Ω.card * 199^t := by
  simpa [containing] using expose (t := t) law density hr hB hd gap hF
    (empty_subset B) (by simpa using hits)

end Lumen.Matched
