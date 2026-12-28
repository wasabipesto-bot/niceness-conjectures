import LiftsLaw
import Timed

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R r m n : ℕ} [NeZero p] [NeZero R]

/-- Remaining nonzero digits after the first j pairs, clipping to the available depth. -/
def leftAt (x : Lower p R r) (v : Words p R m) (j : ℕ) :=
  univ.filter (fresh (path x v) (2 * min (r+m) j))

theorem left_iff (x : Lower p R r) (v : Words p R m) (j : ℕ) (d : Letter p R) :
    d ∈ leftAt x v j ↔ d ≠ 0 ∧ (∀ a, a.val/2 < j → x a ≠ d) ∧
      ∀ b, r+b.val/2 < j → high p R m v b ≠ d := by
  have hl (a : Fin (2*r)) : path x v a.val = x a := by simp [path, a.isLt]
  have hh (b : Fin (2*m)) : path x v (2*r+b.val) = high p R m v b := by
    simp only [path, dite_eq_right (by omega : ¬ 2*r+b.val < 2*r), Nat.add_sub_cancel_left,
      high, digits, digit]
    split <;> rfl
  simp only [leftAt, mem_filter, mem_univ, true_and, fresh]
  apply and_congr_right
  intro _
  constructor
  · intro h
    constructor
    · intro a ha
      rw [← hl a]
      exact h _ (by omega)
    · intro b hb
      rw [← hh b]
      exact h _ (by omega)
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases ha : i < 2*r
    · exact (hl ⟨i,ha⟩).symm ▸ h₁ ⟨i,ha⟩ (by dsimp; omega)
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*r ≤ i)
      have hb : b < 2*m := by omega
      rw [hh ⟨b,hb⟩]
      exact h₂ ⟨b,hb⟩ (by dsimp; omega)

def test (U : Finset (Letter p R)) (x : Lower p R r) (v : Words p R m) : ℂ :=
  if U ⊆ leftAt x v (r+m) then 1 else 0

theorem set_score (U : Finset (Letter p R)) (hU : 0 ∉ U) (x : Lower p R r) (v : Words p R m) :
    (paired p R ∅ x (high p R m v) : ℂ) * test U x v =
      paired p R U x (high p R m v) := by
  let y := high p R m v
  have he : U ⊆ leftAt x v (r+m) ↔ (∀ a, x a ∉ U) ∧ (∀ b, y b ∉ U) := by
    constructor
    · intro h
      exact ⟨fun a ha => ((left_iff _ _ _ _).mp (h ha)).2.1 a (by omega) rfl,
        fun b hb => ((left_iff _ _ _ _).mp (h hb)).2.2 b (by omega) rfl⟩
    · rintro ⟨hx,hy⟩ d hd
      exact (left_iff _ _ _ _).mpr ⟨fun h => hU (h ▸ hd),
        fun a _ h => hx a (h.symm ▸ hd), fun b _ h => hy b (by change high p R m v b ∈ U; rwa [h])⟩
  have aux {a : ℕ} (z : Fin a → Letter p R) :
      ok (insert 0 U) z ↔ ok (insert 0 ∅) z ∧ (∀ i, z i ∉ U) := by
    simp [ok, not_or, forall_and, and_assoc]
  unfold test paired score
  simp only [he, aux]
  unfold y
  by_cases hx : ∀ a, x a ∉ U
  · by_cases hy : ∀ b, high p R m v b ∉ U
    · simp [hx, hy]
    · simp [hy]
  · simp [hx]

variable {I : Type}

/-- This definition uses the remaining alphabet at the specified time. -/
def statistic (s : Finset I) (w : I → ℝ) (tuple : I → Fin n → Letter p R)
    (due : I → Fin n → ℕ) (x : Lower p R r) (v : Words p R m) :=
  ∑ a ∈ s, w a * (if ∀ q, tuple a q ∈ leftAt x v (due a q) then (1:ℝ) else 0)

theorem memberships (tuple : I → Fin n → Letter p R) (due : I → Fin n → ℕ)
    (x : Lower p R r) (v : Words p R m) (a : I) :
    (∀ q, tuple a q ∈ leftAt x v (due a q)) ↔
    respects tuple due 0 a x ∧ respects tuple due r a (high p R m v) := by
  simp only [left_iff, respects, zero_add, forall_and]
  tauto

def exponentialTest (U : Finset (Letter p R)) (s : Finset I) (w : I → ℝ)
    (tuple : I → Fin n → Letter p R) (due : I → Fin n → ℕ) (t u : ℝ)
    (x : Lower p R r) (v : Words p R m) : ℂ :=
  test U x v * Real.exp (t * (statistic s w tuple due x v - u))

theorem exp_score (U : Finset (Letter p R)) (hU : 0 ∉ U) (s : Finset I) (w : I → ℝ)
    (tuple : I → Fin n → Letter p R) (due : I → Fin n → ℕ) (t u : ℝ)
    (x : Lower p R r) (v : Words p R m) :
    (paired p R ∅ x (high p R m v) : ℂ) * exponentialTest U s w tuple due t u x v =
      tilt U s w (respects tuple due 0) (respects tuple due r) t u x (high p R m v) := by
  unfold exponentialTest tilt
  rw [← mul_assoc, set_score U hU, Complex.ofReal_mul]
  simp only [statistic, memberships, stat, event]

end Lumen.Law
end
