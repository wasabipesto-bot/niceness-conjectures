import PCRows

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentCount
open Real Finset Lumen.FirstClean Lumen.LongPortions Lumen.SplitGap Lumen.CurvedUnits
open Lumen.ChildMatch Lumen.SlowChildren
open scoped Classical
variable {q p : ℝ} {b B j i k T : ℕ} {D E F : Finset ℕ}
variable {X Y : Finset Node} {x y : Node}

def selected (q : ℝ) (B b : ℕ) (D : Finset ℕ) (X : Finset Node) :=
  X.filter (Ready q B b D)

theorem pullback (hq : power q) (h : Budget T b B j D) (a : Family q B j X) :
    2*(T:ℝ)^2*((#X:ℝ)-#(selected q B b D X)) ≤ B := by
  obtain ⟨E,F,hc,he⟩ := exceptions hq h
  let U := X.filter fun x => x.P ∈ E
  let V := X.filter fun x => x.Q ∈ F
  have hu : #U ≤ #E := card_le_card_of_injOn Node.P (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx _ hy => a.fast (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have hv : #V ≤ #F := card_le_card_of_injOn Node.Q (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx _ hy => a.slow (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have sub : X ⊆ selected q B b D X ∪ (U ∪ V) := by
    intro x hx
    simp only [selected,U,V,mem_union,mem_filter,hx,true_and]
    by_cases h1 : x.P ∈ E
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x.Q ∈ F
    · exact Or.inr (Or.inr h2)
    exact Or.inl (he x (a.live x hx) h1 h2)
  have hd := (card_le_card sub).trans (card_union_le _ _)
  have hm : #X ≤ #(selected q B b D X) + (#E + #F) :=
    hd.trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add hu hv)) _)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc
  rw [sub_le_iff_le_add,add_comm]
  exact_mod_cast hm

theorem radix {P Q r s : ℕ} (hr : r < b) (hs : s < b)
    (he : b*P+r = b*Q+s) : P = Q ∧ r = s := by
  have eq : P = Q := by
    rcases lt_trichotomy P Q with h|h|h
    · have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hh
      omega
    · exact h
    have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hh
    omega
  subst Q
  exact ⟨rfl,Nat.add_left_cancel he⟩

theorem next_live (a : Live q B j x) (h : Edge q B b D x i) :
    Live q (b*B) (j+1) (nextNode q B b x i) := by
  unfold Edge at h
  have h1 := (not_or.mp (mt mem_union.mpr h.fst_new)).2
  have h2 := (not_or.mp (mt mem_union.mpr h.snd_new)).2
  have h3 : i ∉ insert (label q B b x.P x.Q i) x.H := by simp [h.distinct,h1]
  constructor
  · rw [Nat.cast_mul]
    exact propagate a.guard h
  · rw [Nat.cast_mul]
    exact h.portion
  simp only [nextNode,card_insert_of_notMem h3,card_insert_of_notMem h2,a.size]
  omega

end Lumen.ParentCount
end
