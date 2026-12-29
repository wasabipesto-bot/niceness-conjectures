import TupleEvents

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tuple
open Finset Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R r m k n j i l t : ℕ} [NeZero p] [NeZero R]
variable {u D : ℝ}

variable (z : Test p R) (a : Fin z.atoms) (i : ℕ) (d : Path p R)

def firstLoss : ℝ := if alive z i d a ∧ hit z i d a then 1 else 0

def slot (second : Bool) : ℝ := ∑ q ∈ live z i, touched z a q i second d

def two : ℝ := slot z a i d false + slot z a i d true

def pair (q q' : Fin z.arity) : ℝ :=
  if d (2*i) = z.digits a q ∧ d (2*i+1) = z.digits a q' then 1 else 0

def overlap : ℝ := ∑ q ∈ live z i, ∑ q' ∈ live z i, pair z a i d q q'

def meets (y : Letter p R) := ∃ q ∈ live z i, y = z.digits a q

theorem slot_eq (hin : Function.Injective (z.digits a)) (second : Bool) :
    slot z a i d second =
      if alive z i d a ∧ meets z a i (if second then d (2*i+1) else d (2*i))
      then 1 else 0 := by
  unfold slot
  let y := if second then d (2*i+1) else d (2*i)
  by_cases h : alive z i d a ∧ meets z a i y
  · rw [ite_eq_left h]
    obtain ⟨ha,q,hq,hx⟩ := h
    rw [sum_eq_single_of_mem q hq]
    · exact ite_eq_left ⟨ha,hx⟩
    · intro b _ hne
      unfold touched
      exact ite_eq_right fun e => hne (hin (e.2.symm.trans hx))
  · rw [ite_eq_right h]
    exact sum_eq_zero fun q hq => ite_eq_right fun e => h ⟨e.1,q,hq,e.2⟩

omit [NeZero p] [NeZero R] in
theorem pair_pos (q q' : Fin z.arity) : 0 ≤ pair z a i d q q' := by
  unfold pair
  split <;> norm_num

omit [NeZero p] [NeZero R] in
theorem caught (hs : meets z a i (d (2*i))) (hc : meets z a i (d (2*i+1))) :
    1 ≤ overlap z a i d := by
  obtain ⟨q,hq,eq⟩ := hs
  obtain ⟨q',hq',eq'⟩ := hc
  have ht : 1 = pair z a i d q q' := (ite_eq_left ⟨eq,eq'⟩).symm
  rw [ht]
  refine le_trans (single_le_sum (f := pair z a i d q)
    (fun _ _ => pair_pos ..) hq') ?_
  exact single_le_sum (f := fun j => ∑ k ∈ live z i, pair z a i d j k)
    (fun _ _ => sum_nonneg fun _ _ => pair_pos ..) hq

theorem once (hin : Function.Injective (z.digits a)) :
    firstLoss z a i d ≤ two z a i d ∧ two z a i d ≤ firstLoss z a i d + overlap z a i d := by
  have ho : 0 ≤ overlap z a i d := sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_pos ..
  have hit_iff : hit z i d a ↔ meets z a i (d (2*i)) ∨ meets z a i (d (2*i+1)) := by
    simp only [hit,meets,live_iff]
    grind
  rw [two,firstLoss,slot_eq z a i d hin,slot_eq z a i d hin]
  simp only [hit_iff,Bool.false_eq_true,ite_false,ite_true]
  have hh := caught z a i d
  by_cases ha : alive z i d a <;> by_cases hs : meets z a i (d (2*i)) <;>
    by_cases hc : meets z a i (d (2*i+1)) <;>
    simp [ha,hs,hc] at hh ⊢ <;> linarith

end Lumen.Tuple
end
