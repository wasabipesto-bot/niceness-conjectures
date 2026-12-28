import Timed

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical

/-- Bins at every deadline, both types of word class, b^40 further slots.
    A sign accompanies every slot. Finite lists may be padded with zero tests. -/
abbrev Slot (p R n s : ℕ) :=
  Bool × ((Fin R × Fin (s+1)) ⊕ Fin (R^n) ⊕ Fin (R^(n+1)) ⊕ Fin ((p*R)^40))

theorem count (p R n s : ℕ) :
    Fintype.card (Slot p R n s) =
      2 * (R*(s+1) + (R^n + (R^(n+1) + (p*R)^40))) := by
  simp only [Slot, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

variable {p R n s A : ℕ}

theorem slots (hp : 5 ≤ p) (hr : 0 < R) (hs : s ≤ p*R) (hR : R ≤ p^A) :
    Fintype.card (Slot p R n s) ≤ p^((A+1)*(n+46)) := by
  let b := p*R
  have hb : 5 ≤ b := by unfold b; exact hp.trans (by nlinarith)
  have h1 : R ≤ b := by unfold b; nlinarith
  have h2 : b ≤ p^(A+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ hR
  have aux (x d : ℕ) (hx : x ≤ b) (hd : d ≤ n+40) : x^d ≤ b^(n+40) :=
    (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (by omega) hd)
  have he : R*(s+1) ≤ 2*b^(n+40) := by
    have ht : s ≤ b := hs
    calc
      _ ≤ b*(2*b) := Nat.mul_le_mul h1 (by omega)
      _ = 2*b^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (aux _ _ le_rfl (by omega))
  rw [count]
  calc
    _ ≤ 10*b^(n+40) := by
      have h3 := aux R n h1 (by omega)
      have h4 := aux R (n+1) h1 (by omega)
      have h5 := aux b 40 le_rfl (by omega)
      change 2*(R*(s+1) + (R^n + (R^(n+1) + b^40))) ≤ _
      omega
    _ ≤ b^(n+46) := by
      have h6 : 10 ≤ b^6 := by
        exact le_trans (by decide : 10 ≤ 5^6) (Nat.pow_le_pow_left hb _)
      rw [show n+46=6+(n+40) by omega, pow_add b 6 (n+40)]
      exact Nat.mul_le_mul_right _ h6
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h2 _

end Lumen.Family
end
