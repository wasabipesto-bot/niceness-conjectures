import PCPairs

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentCount
open Real Finset Lumen.FirstClean Lumen.LongPortions Lumen.SplitGap Lumen.CurvedUnits
open Lumen.ChildMatch Lumen.SlowChildren
open scoped Classical
variable {q p : ℝ} {b B j i k T : ℕ} {D E F : Finset ℕ}
variable {X Y : Finset Node} {x y : Node}

theorem in_advance (hy : y ∈ advance q B b D X) :
    ∃ x ∈ X, ∃ i, Edge q B b D x i ∧ nextNode q B b x i = y := by
  obtain ⟨⟨x,i⟩,hz,he⟩ := mem_image.mp hy
  obtain ⟨hx,_,hh⟩ := member hz
  exact ⟨x,hx,i,hh,he⟩

theorem next_family (hq : power q) (h : Budget T b B j D) (a : Family q B j X) :
    Family q (b*B) (j+1) (advance q B b D X) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,i,hc,rfl⟩ := in_advance hy
    exact next_live (a.live _ hx) hc
  · intro u hu v hv he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨z',hz',rfl⟩ := mem_image.mp hv
    exact congrArg (update q B b) (fst_inj a hz hz' he)
  intro u hu v hv he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hv
  exact congrArg (update q B b) (snd_inj hq h a hz hz' he)

theorem next_count (a : Family q B j X) :
    (#(selected q B b D X):ℝ)*((b:ℝ)/200) ≤ (#(advance q B b D X):ℝ) := by
  have hin : Set.InjOn (update q B b) ↑(pairs q B b D X) := by
    intro u hu v hv he
    exact fst_inj a hu hv (congrArg Node.P he)
  rw [advance,card_image_of_injOn hin,pairs,card_sigma,Nat.cast_sum]
  have ha (x : Node) (hx : x ∈ selected q B b D X) :
      (b:ℝ)/200 ≤ (#(sons q B b D x):ℝ) := (mem_filter.mp hx).2.count
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum ha

theorem grow (hq : power q) (h : Budget T b B j D) (a : Family q B j X) :
    Family q (b*B) (j+1) (advance q B b D X) ∧
    ((#X:ℝ)-B/(2*(T:ℝ)^2))*((b:ℝ)/200) ≤ (#(advance q B b D X):ℝ) := by
  have ht : (0:ℝ) < T := by exact_mod_cast (show 0 < T by have := h.param; omega)
  refine ⟨next_family hq h a, le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (next_count a)⟩
  rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]
  exact pullback hq h a

end Lumen.ParentCount
end
