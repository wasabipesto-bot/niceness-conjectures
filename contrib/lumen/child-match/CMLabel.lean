import CMCover

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {P Q b i j r u v : ℕ} {D : Finset ℕ}

variable (c : Cover q B b P Q u v)
include c

theorem label_spec (hi : i ∈ kept q P B b D u v) :
    digit (slow q B b P i) = b*Q + label q B b P Q i ∧ label q B b P Q i < b := by
  have h : Fits (slow q B b P i) := (chosen c hi).slow
  obtain ⟨hl,hu⟩ := in_slow c hi
  have h1 : b*Q ≤ digit (slow q B b P i) := Nat.le_floor (by rw [Nat.cast_mul]; exact hl)
  have h2 : digit (slow q B b P i) < b*Q+b := by
    rw [digit,Nat.floor_lt h.nonneg,Nat.cast_add,Nat.cast_mul]
    linarith only [h.wide,hu]
  unfold label
  omega

theorem ordered_labels (hi : i ∈ kept q P B b D u v) (hj : j ∈ kept q P B b D u v)
    (h : i < j) : label q B b P Q i < label q B b P Q j := by
  have fi := chosen c hi
  have fj := chosen c hj
  have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
  have h1 : origin P b i+1 ≤ origin P b j := by unfold origin; linarith only [hij]
  have h2 := fi.right.trans (h1.trans fj.left)
  have h3 : 0 ≤ (fast q B b P i).hi := by linarith only [fi.fast.nonneg,fi.fast.wide]
  have h4 : digit (slow q B b P i) < digit (slow q B b P j) :=
    ordered fi.slow fj.slow (height_mono c.row.exponent (big c) h3 h2)
  rw [(label_spec c hi).1,(label_spec c hj).1] at h4
  exact Nat.lt_of_add_lt_add_left h4

theorem injective (D : Finset ℕ) : Set.InjOn (label q B b P Q) ↑(kept q P B b D u v) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((ordered_labels c hi hj h).ne he).elim
  · exact h
  exact ((ordered_labels c hj hi h).ne he.symm).elim

theorem witness (hp : q*p = 1) (hi : i ∈ kept q P B b D u v) :
    Supports (graph p (b*B) (origin Q b (label q B b P Q i)))
      (speed p (b*B) (origin Q b (label q B b P Q i))) := by
  have h := chosen c hi
  have hl := (cell c (mem_filter.mp hi).1).low
  refine supports hp (big c) h (by linarith only [big c,hl,h.left]) ?_
  change _ = (digit (slow q B b P i):ℝ)
  rw [(label_spec c hi).1,index_cast]

end Lumen.ChildMatch
end
