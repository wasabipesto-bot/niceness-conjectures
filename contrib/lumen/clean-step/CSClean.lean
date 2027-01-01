import CRRecord
import Offsets

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

def mark (Z : Finset ℕ) (n : ℕ) (S : Finset ℕ) : ℂ :=
  if S ⊆ Z ∧ #S = n then 1 else 0

def forbidden (b : ℕ) (Z : Finset ℕ) := univ.filter (fun a : Fin b => a.val ∉ Z)

def used (x : Fin n → Fin b) := univ.image (fun j => (x j).val)

theorem used_le (x : Fin n → Fin b) : #(used x) ≤ n := by
  simpa [used] using (card_image_le (s := univ) (f := fun j => (x j).val))

theorem used_full (x : Fin n → Fin b) : #(used x) = n ↔ Function.Injective x := by
  unfold used
  conv => lhs; rhs; rw [← show #(univ : Finset (Fin n)) = n by simp]
  rw [card_image_iff]
  exact ⟨fun h _ _ he => h (mem_univ _) (mem_univ _) (congrArg Fin.val he),
    fun h _ _ _ _ he => h (Fin.ext he)⟩

theorem used_ok (x : Fin n → Fin b) :
    ok (forbidden b Z) x ↔ #(used x) = n ∧ used x ⊆ Z := by
  rw [ok,used_full]
  simp [used,forbidden,image_subset_iff]

theorem used_apart (x : Fin n → Fin b) (y : Fin l → Fin b) :
    apart x y ↔ Disjoint (used x) (used y) := by
  rw [apart,disjoint_left]
  constructor
  · intro h a ha hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨k,_,he⟩ := mem_image.mp hb
    exact h j k (Fin.ext he.symm)
  · intro h j k he
    exact h (mem_image.mpr ⟨j,mem_univ j,rfl⟩)
      (mem_image.mpr ⟨k,mem_univ k,congrArg Fin.val he.symm⟩)

theorem joint (Z : Finset ℕ) (x : Fin n → Fin b) (y : Fin l → Fin b) :
    (Redraw.clean (forbidden b Z) x y : ℂ) = mark Z (n+l) (used x ∪ used y) := by
  have he : (ok (forbidden b Z) x ∧ ok (forbidden b Z) y ∧ apart x y) ↔
      (used x ∪ used y ⊆ Z ∧ #(used x ∪ used y) = n+l) := by
    rw [used_ok,used_ok,used_apart,← card_union_eq_card_add_card,union_subset_iff]
    have := card_union_le (used x) (used y)
    have := used_le x
    have := used_le y
    constructor
    · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hu⟩
      exact ⟨⟨hx',hy'⟩,by omega⟩
    · rintro ⟨⟨hx,hy⟩,hu⟩
      exact ⟨⟨by omega,hx⟩,⟨by omega,hy⟩,by omega⟩
  simp [Redraw.clean,mark,he,apply_ite Complex.ofReal]

end Lumen.CleanStep
end
