import CRPStarts

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D : Finset ℕ}

def fresh (q B : ℝ) (b P Q : ℕ) (D H : Finset ℕ) (u v : ℕ) :=
  (both q B b P Q D u v).filter fun i =>
    label q B b P Q i ≠ i ∧ i ∉ H ∧ label q B b P Q i ∉ H

variable (c : Cover q B b P Q u v)
include c

theorem repeat_count (ha : Away q B b P u v K) (hK : 0 < K) (D : Finset ℕ) :
    #(repeats q B b P Q D u v) ≤ K := by
  let S := repeats q B b P Q D u v
  change #S ≤ K
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty]; omega
  let i := S.min' h
  have sub : S ⊆ Ico i (i+K) := by
    intro j hj
    have hl : i ≤ j := S.min'_le j hj
    refine mem_Ico.mpr ⟨hl,?_⟩
    rcases hl.eq_or_lt with e|e
    · omega
    exact distance c ha hK (S.min'_mem h) hj e
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

theorem loss (ha : Away q B b P u v K) (hK : 0 < K) (D H : Finset ℕ) :
    #(both q B b P Q D u v) ≤ #(fresh q B b P Q D H u v) + K + 2*#H := by
  let S := both q B b P Q D u v
  let A := S.filter fun i => i ∈ H
  let C := S.filter fun i => label q B b P Q i ∈ H
  let R := repeats q B b P Q D u v
  let F := fresh q B b P Q D H u v
  have h1 : #A ≤ #H := card_le_card fun _ hi => (mem_filter.mp hi).2
  have h2 : #C ≤ #H := by
    refine card_le_card_of_injOn (label q B b P Q) (fun _ hi => (mem_filter.mp hi).2) ?_
    intro i hi j hj
    exact Lumen.ChildMatch.injective c D (mem_filter.mp (mem_filter.mp hi).1).1
      (mem_filter.mp (mem_filter.mp hj).1).1
  have h3 : #R ≤ K := repeat_count c ha hK D
  have sub : S ⊆ (F ∪ R) ∪ (A ∪ C) := by
    intro i hi
    change i ∈ both q B b P Q D u v at hi
    simp only [mem_union,F,R,A,C,S,fresh,repeats,mem_filter]
    tauto
  have h4 := (card_le_card sub).trans (card_union_le (F ∪ R) (A ∪ C))
  have h5 := card_union_le F R
  have h6 := card_union_le A C
  change #S ≤ #F + K + 2*#H
  omega

end Lumen.ChildRepeats
end
