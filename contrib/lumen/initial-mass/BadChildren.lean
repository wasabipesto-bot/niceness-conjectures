import DigitTests

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Start
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent Lumen.Energy
open scoped BigOperators Classical

variable {p R i j l d m c y t u : ℕ}

variable [NeZero p] [NeZero R]
variable {v : ℕ → ℕ}

def forbidden (x : Path p R) (n : ℕ) : Finset (Letter p R) :=
  insert 0 ((range n).image x)

theorem outside {x z : Path p R} {b : Letter p R} (he : agree z x m)
    (hb : b ∉ forbidden x m) : fresh z m b := by
  refine ⟨fun h => hb (h.symm ▸ mem_insert_self ..), ?_⟩
  intro j hj h
  exact hb (mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr hj,(he j hj).symm.trans h⟩))

theorem extend {x z : Path p R} (he : agree z x m) (hx : legal x m)
    (ha : z m ∉ forbidden x m) (hb : z (m+1) ∉ forbidden x m)
    (hne : z m ≠ z (m+1)) : legal z (m+2) := by
  have hf := outside he hb
  rw [legal_succ, legal_succ]
  refine ⟨⟨(legal_eq he).mpr hx, outside he ha⟩, hf.1, ?_⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · exact hf.2 i h
  · exact hne

theorem old_hit (x : Path p R) (m : ℕ) {f : Fin p → Letter p R}
    (hf : Function.Injective f) :
    #{a | f a ∈ forbidden x m} ≤ m+1 := by
  refine le_trans (card_le_card_of_injOn f (t := forbidden x m)
    (fun _ ha => (mem_filter.mp ha).2) hf.injOn) ?_
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (card_range m).le) 1)

theorem rejected (hp : p.Prime) (h : 3 < p) (hc : p.Coprime R)
    (hv : ∀ i, R^i*v i ≡ 1 [MOD p^i])
    (hl : 1 ≤ l) (hy : y ≡ 2 [MOD p]) (hx : legal (atDepth p R v l y) (2*l)) :
    #{t : Fin p | ¬ legal (child p R v l y t) (2*(l+1))} ≤ 4*l+3 := by
  let x := atDepth p R v l y
  let z := child p R v l y
  let A (j : ℕ) := univ.filter fun t => z t (2*l+j) ∈ forbidden x (2*l)
  let B := univ.filter fun t => z t (2*l) = z t (2*l+1)
  have H (j : ℕ) (hj : j < 2) : #(A j) ≤ 2*l+1 :=
    old_hit x (2*l) (injective_digit hp h hc hv hl hy hj)
  have hd : #B ≤ 1 := diagonal hp h hc hv hl hy
  refine le_trans (card_le_card (t := A 0 ∪ A 1 ∪ B) ?_) ?_
  · intro t ht
    by_contra he
    simp only [mem_union,A,B,mem_filter,mem_univ,true_and,not_or] at he
    apply (mem_filter.mp ht).2
    rw [Nat.mul_add,Nat.mul_one]
    exact extend (prefix_lift hc hv l y t) hx he.1.1 he.1.2 he.2
  · have h₁ := card_union_le (A 0) (A 1)
    have h₂ := card_union_le (A 0 ∪ A 1) B
    have h₃ := H 0 (by decide)
    have h₄ := H 1 (by decide)
    omega

end Lumen.Start
end
