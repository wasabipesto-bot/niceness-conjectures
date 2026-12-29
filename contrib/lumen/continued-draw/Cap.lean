import FreeRun

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

def survives (x : Lower p R r) (v : Words p R m) (k : ℕ) :=
  under (path x v) (2*r+2*k)

def mask (x : Lower p R r) (k : ℕ) (f : Words p R m → ℂ) (v : Words p R m) : ℂ :=
  if survives x v k then f v else 0

omit [NeZero p] in
theorem previous (d : Path p R) (n : ℕ) : under d (n+1) → under d n := by
  intro h s
  have := h s
  rw [next_count] at this
  split at this <;> omega

omit [NeZero p] in
theorem cap_step (d : Path p R) (n : ℕ) :
    under d (n+1) ↔ under d n ∧ used d n (offset p R (d n)) < p/2 := by
  constructor
  · intro h
    have := h (offset p R (d n))
    rw [next_count,ite_eq_left rfl] at this
    exact ⟨previous d n h,this⟩
  · rintro ⟨h,h'⟩ s
    rw [next_count]
    split
    next he => rw [← he]; exact h'
    next => exact h s

theorem cap_rate (d : Path p R) (n : ℕ) :
    (if under d n then odds d n (d n) else 0) =
      if under d (n+1) then rate d n (d n) else 0 := by
  rw [cap_step]
  dsimp only [odds,rate,factor]
  split_ifs <;> first | rfl | tauto

theorem cap_pair (x : Lower p R r) (v : Words p R m) (k : ℕ) :
    (if survives x v k then charge x v k else 0) =
      if survives x v (k+1) then density x v k else 0 := by
  let d := path x v
  let j := 2*r+2*k
  have h : charge x v k = odds d j (d j)*odds d (j+1) (d (j+1)) := by
    unfold d j
    rw [square,cube]
    rfl
  rw [h]
  unfold survives
  rw [show 2*r+2*(k+1)=j+1+1 by unfold j; omega]
  change (if under d j then _ else _) = if under d (j+1+1) then
    rate d j (d j) * rate d (j+1) (d (j+1)) else 0
  have move (A : Prop) [Decidable A] (a b : ℝ) :
      (if A then a*b else 0) = (if A then a else 0)*b := by split <;> simp
  rw [move, cap_rate, ← move, mul_comm (rate ..), move, cap_rate, ← move,
    mul_comm (rate d (j+1) _)]

theorem freeze_cap (x : Lower p R r) (w : Words p R m) (hk : k ≤ m) (a b : ℕ) :
    survives x (turn w k a b) k ↔ survives x w k := by
  simp only [survives, under, used_eq (freeze x w hk a b)]

theorem stop_back (x : Lower p R r) (v : Words p R m) (k : ℕ) :
    survives x v (k+1) → survives x v k := by
  unfold survives
  rw [show 2*r+2*(k+1) = 2*r+2*k+1+1 by omega]
  exact fun h => previous _ _ (previous _ _ h)

theorem pair_gate (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ) (z : ℂ) :
    let v := turn w k a b
    (if survives x w k then (charge x v k : ℂ)*z else 0) =
      (density x v k : ℂ)*(if survives x v (k+1) then z else 0) := by
  intro v
  rw [← freeze_cap x w hk.le a b]
  change (if survives x v k then (charge x v k : ℂ)*z else 0) = _
  calc
    _ = ((if survives x v k then charge x v k else 0 : ℝ) : ℂ)*z := by split <;> simp
    _ = _ := by rw [cap_pair]; split <;> simp

end Lumen.Continue
end
