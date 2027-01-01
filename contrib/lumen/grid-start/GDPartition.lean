import GDRank

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

theorem pieces (hb : 0 < b) (T : ℕ) (Z : Finset ℕ) :
    clean b T Z = ⋃ k ∈ range (2*b^T-1), piece b T Z k := by
  ext t
  rw [Set.mem_iUnion₂]
  exact ⟨fun ht => ⟨_,mem_range.mpr (index_lt hb T ht.1),ht,rfl⟩,
    fun ⟨_,_,ht⟩ => ht.1⟩

theorem measurable (hb : 0 < b) (T : ℕ) (Z : Finset ℕ) :
    MeasurableSet (clean b T Z) := by
  rw [pieces hb]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ => (connected hb T Z k).measurableSet

theorem total_volume (hb : 0 < b) (T : ℕ) (Z : Finset ℕ) :
    volume.real (clean b T Z) =
      ∑ k ∈ range (2*b^T-1), volume.real (piece b T Z k) := by
  rw [pieces hb]
  refine measureReal_biUnion_finset ?_ (fun k _ => (connected hb T Z k).measurableSet)
    (fun k _ => finite_volume fun _ hx => hx.1.1)
  exact fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ hx hy => hne (hx.2.symm.trans hy.2)

def points (b T : ℕ) (Z : Finset ℕ) (N ξ : ℝ) (k : ℕ) :=
  (good b T Z N ξ).filter (fun i => index b T (sample ξ N i) = k)

theorem mem_points (hn : 0 < N) {i : ℤ} :
    i ∈ points b T Z N ξ k ↔ sample ξ N i ∈ piece b T Z k := by
  rw [points,mem_filter,good,mem_filter,mem_wide hn]
  rfl

theorem total_count (hb : 0 < b) (hn : 0 < N) (ξ : ℝ) (T : ℕ) (Z : Finset ℕ) :
    (#(good b T Z N ξ):ℝ) =
      ∑ k ∈ range (2*b^T-1), (#(points b T Z N ξ k):ℝ) := by
  let g := fun i => index b T (sample ξ N i)
  have h (i : ℤ) (hi : i ∈ good b T Z N ξ) : g i ∈ range (2*b^T-1) :=
    mem_range.mpr (index_lt hb T ((mem_wide hn).mp (mem_filter.mp hi).1))
  have he := sum_card_fiberwise_eq_card_filter (good b T Z N ξ) (range (2*b^T-1)) g
  rw [filter_true_of_mem h] at he
  rw [← Nat.cast_sum]
  exact congrArg (Nat.cast (R:=ℝ)) he.symm

end Lumen.GridStart
end
