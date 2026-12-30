import VSGeometry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shell
open Finset Real Lumen.Fejer
open scoped BigOperators Classical
variable {K : ℕ} {R β : ℝ} {u v : ℤ}

/-- A cover may count an element more than once, as at a tie. -/
theorem cover {ι κ : Type*} {s : Finset ι} {t : Finset κ} {B : ℝ}
    (p : κ → ι → Prop) [∀ j, DecidablePred (p j)]
    (hc : ∀ i ∈ s, ∃ j ∈ t, p j i)
    (hb : ∀ j ∈ t, (#(s.filter (p j)):ℝ) ≤ B) :
    (#s:ℝ) ≤ #t * B := by
  have ht : s ⊆ t.biUnion (fun j => s.filter (p j)) := by
    intro i hi
    obtain ⟨j,hj,he⟩ := hc i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,he⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_card_nsmul _ _ _ hb).trans_eq (nsmul_eq_mul _ _)

theorem box_size {m : ℤ} (hm : 0 ≤ m) :
    (#(Icc (-m) m):ℝ) = 2*(m:ℝ)+1 := by
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

theorem box_bound (K : ℕ) (hK : 0 < K) :
    (#(Icc (-((2*K:ℕ):ℤ)) ((2*K:ℕ):ℤ)):ℝ) ≤ 5*K := by
  rw [box_size (by positivity)]
  push_cast
  linarith only [show (1:ℝ) ≤ K by exact_mod_cast hK]

theorem short_interval {s : Finset ℤ}
    (hs : ∀ u ∈ s, ∀ w ∈ s, u ≤ w → w-u ≤ 8) : (#s:ℝ) ≤ 9 := by
  rcases s.eq_empty_or_nonempty with rfl | he
  · simp
  let m := s.min' he
  have ht : s ⊆ Icc m (m+8) := by
    intro w hw
    have hm : m ≤ w := min'_le s _ hw
    have h := hs m (min'_mem _ _) w hw hm
    exact mem_Icc.mpr ⟨hm,by omega⟩
  refine (Nat.cast_le.mpr (card_le_card ht)).trans ?_
  rw [Int.card_Icc,show m+8+1-m = 9 by omega]
  norm_num

end Lumen.Shell
end
