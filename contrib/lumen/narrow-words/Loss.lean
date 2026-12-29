import Tests

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Narrow
open Finset
open scoped BigOperators Classical

theorem cover {α ι : Type} {S : Finset α} (I : Finset ι) (f : ι → Finset α)
    {p m : ℕ} (h : ∀ x ∈ S, ∃ i ∈ I, x ∈ f i) (hf : ∀ i ∈ I, #(f i)*p ≤ m) :
    #S*p ≤ #I*m := by
  have h' : S ⊆ I.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  calc
    _ ≤ (∑ i ∈ I, #(f i))*p :=
      Nat.mul_le_mul_right _ ((card_le_card h').trans card_biUnion_le)
    _ = ∑ i ∈ I, #(f i)*p := sum_mul ..
    _ ≤ ∑ _i ∈ I, m := sum_le_sum hf
    _ = _ := by simp

def repeats (b n x : ℕ) : Prop := ∃ i j : ℕ, i < j ∧ j < n ∧ digit b i x = digit b j x

def hits (b n : ℕ) (F : Finset ℕ) (x : ℕ) : Prop := ∃ i < n, digit b i x ∈ F

def meets (b n x y : ℕ) : Prop := ∃ i < n, ∃ j < n, digit b i x = digit b j y

variable {b p n C D : ℕ} {X Y : Finset ℕ}

theorem internal (h : Tests p b n C X) :
    #(X.filter (repeats b n))*p ≤ n*n*(C*#X) := by
  let I := range n ×ˢ range n
  let f := fun ij : ℕ × ℕ => X.filter fun x =>
    ij.1 < ij.2 ∧ digit b ij.1 x = digit b ij.2 x
  have size : #I = n*n := by simp [I]
  rw [← size]
  apply cover I f
  · intro x hx
    obtain ⟨hx,i,j,hij,hj,e⟩ := mem_filter.mp hx
    exact ⟨(i,j), mem_product.mpr ⟨mem_range.mpr (hij.trans hj), mem_range.mpr hj⟩,
      mem_filter.mpr ⟨hx,hij,e⟩⟩
  · rintro ⟨i,j⟩ hij
    by_cases l : i < j
    · exact h.collision i j l (mem_range.mp (mem_product.mp hij).2) _ (filter_subset ..)
        fun x hx => (mem_filter.mp hx).2.2
    · simp [f,l]

theorem avoidance (h : Tests p b n C X) (F : Finset ℕ) :
    #(X.filter (hits b n F))*p ≤ n*#F*(C*#X) := by
  let I := range n ×ˢ F
  let f := fun iz : ℕ × ℕ => X.filter fun x => digit b iz.1 x = iz.2
  have size : #I = n*#F := by simp [I]
  rw [← size]
  apply cover I f
  · intro x hx
    obtain ⟨hx,i,hi,e⟩ := mem_filter.mp hx
    exact ⟨(i,digit b i x),mem_product.mpr ⟨mem_range.mpr hi,e⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
  · rintro ⟨i,z⟩ hiz
    exact h.atom i (mem_range.mp (mem_product.mp hiz).1) z _ (filter_subset ..)
      fun x hx => (mem_filter.mp hx).2

/-- Use the ordinary test on the second side to save a factor of four. -/
theorem between (X : Finset ℕ) (hy : Tests p b n D Y) :
    #((X ×ˢ Y).filter (fun xy => meets b n xy.1 xy.2))*p ≤ n*n*D*#X*#Y := by
  let I := (range n ×ˢ range n) ×ˢ X
  let f := fun u : (ℕ × ℕ) × ℕ => ({u.2} : Finset ℕ) ×ˢ
    (Y.filter fun y => digit b u.1.2 y = digit b u.1.1 u.2)
  have size : n*n*D*#X*#Y = #I*(D*#Y) := by simp [I]; ring
  rw [size]
  apply cover I f
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,i,hi,j,hj,e⟩ := mem_filter.mp h
    obtain ⟨hx,hy'⟩ := mem_product.mp hxy
    exact ⟨((i,j),x),mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,hx⟩,
      mem_product.mpr ⟨mem_singleton.mpr rfl,mem_filter.mpr ⟨hy',e.symm⟩⟩⟩
  · rintro ⟨⟨i,j⟩,x⟩ h
    have hj : j < n := mem_range.mp (mem_product.mp (mem_product.mp h).1).2
    simp only [f, card_product, card_singleton, one_mul]
    exact hy.atom j hj (digit b i x) _ (filter_subset ..) fun y ey => (mem_filter.mp ey).2

/-- Both words must avoid F and have disjoint digit sets. -/
def clean (b n : ℕ) (F : Finset ℕ) (xy : ℕ × ℕ) : Prop :=
  ¬ hits b n F xy.1 ∧ ¬ hits b n F xy.2 ∧ ¬ meets b n xy.1 xy.2

/-- X' and Y' can already be restricted to distinct words in a remaining alphabet.
    The error is on the original product space, even for tiny X' or Y'. -/
theorem product_loss (hx : Tests p b n C X) (hy : Tests p b n D Y)
    (F : Finset ℕ) {X' Y' : Finset ℕ} (sx : X' ⊆ X) (sy : Y' ⊆ Y) :
    let G := (X' ×ˢ Y').filter (clean b n F)
    #G ≤ #X'*#Y' ∧ #X'*#Y'*p ≤ #G*p + (n*n*D+n*#F*(C+D))*#X*#Y := by
  intro G
  let A := X.filter (hits b n F) ×ˢ Y
  let B := X ×ˢ Y.filter (hits b n F)
  let E := (X ×ˢ Y).filter fun xy => meets b n xy.1 xy.2
  have hG : G ⊆ X' ×ˢ Y' := filter_subset ..
  have sub : (X' ×ˢ Y') \ G ⊆ (A ∪ B) ∪ E := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,hg⟩ := mem_sdiff.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hxy
    have xx : x ∈ X := sx h₁
    have yy : y ∈ Y := sy h₂
    by_cases ex : hits b n F x
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨xx,ex⟩,yy⟩))
    by_cases ey : hits b n F y
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨xx,mem_filter.mpr ⟨yy,ey⟩⟩))
    have em : meets b n x y := by
      by_contra he
      exact hg (mem_filter.mpr ⟨hxy,ex,ey,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨xx,yy⟩,em⟩)
  have hA : #A*p ≤ n*#F*(C*#X)*#Y := by
    unfold A
    rw [card_product,mul_right_comm]
    exact Nat.mul_le_mul_right _ (avoidance hx F)
  have hB : #B*p ≤ #X*(n*#F*(D*#Y)) := by
    unfold B
    rw [card_product,mul_assoc]
    exact Nat.mul_le_mul_left _ (avoidance hy F)
  have hE : #E*p ≤ n*n*D*#X*#Y := between X hy
  have lost : #((X' ×ˢ Y') \ G) ≤ #A + #B + #E :=
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  rw [← card_product]
  refine ⟨card_le_card hG,?_⟩
  calc
    _ = #G*p + #((X' ×ˢ Y') \ G)*p := by
      rw [add_comm, ← add_mul, card_sdiff_add_card_eq_card hG]
    _ ≤ #G*p + (#A + #B + #E)*p := Nat.add_le_add_left (Nat.mul_le_mul_right _ lost) _
    _ ≤ #G*p + (n*#F*(C*#X)*#Y + #X*(n*#F*(D*#Y)) + n*n*D*#X*#Y) := by
      rw [add_mul, add_mul]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hA hB) hE) _
    _ = _ := by ring

end Lumen.Narrow
