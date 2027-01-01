import CTWeights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousTime
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ}

def center (w : ℝ) (j : ℕ) := start w j + w/2

theorem center_dist (g : Grid M R N w) {j : ℕ} (hj : j ∈ range M)
    (ht : t ∈ Set.Icc (start w j) (start w j + w)) :
    t ∈ Set.Icc (0:ℝ) 1 ∧ center w j ∈ Set.Icc (0:ℝ) 1 ∧ |t-center w j| ≤ w/2 := by
  have h1 : 0 ≤ start w j :=
    add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg j) g.hw.le)
  have h2 : start w j + w ≤ 1 := by
    have e : start w M ≤ 1 := by rw [start,g.hm]; norm_num
    exact (step_le g.hw (mem_range.mp hj)).trans e
  refine ⟨⟨h1.trans ht.1,ht.2.trans h2⟩,?_,?_⟩
  · rw [center,Set.mem_Icc]
    constructor <;> linarith only [h1,h2,g.hw]
  · rw [center,abs_le]
    constructor <;> linarith only [ht.1,ht.2]

theorem freeze (g : Grid M R N w) (hH : 0 < H) (hs : Small (poly D a))
    (hf : Regular D (poly D a)) (β ξ : ℝ) :
    ‖empirical N ξ (atCurve H R β (poly D a)) -
      observed R N ξ w (fun j => powerTest H β (poly D a) (center w j))‖ ≤
      cost D H β (w/2) := by
  apply avg_change _ _ _ (by have := g.hw; unfold Sampled.cost; positivity)
  intro j hj
  rw [← Intervals.cover g.hn g.hw g.hm ξ] at hj
  obtain ⟨k,hk,hj⟩ := mem_biUnion.mp hj
  have ht := (mem_window g.hn).mp hj
  obtain ⟨h1,h2,h3⟩ := center_dist g hk (Set.Ico_subset_Icc_self ht)
  rw [cell_eq g.hn g.hw hj]
  exact power_change hH hs hf h1 h2 h3 _ _

theorem diagonal_abs (hH : 0 < H) (hs : Small (poly D a)) (β t : ℝ) :
    |diagonal D H β t a| ≤ 4 := by
  let q := 2*D+1
  have hq : 2*D < q := Nat.lt_succ_self _
  have hn : (#(nodes q):ℂ) = (q:ℂ)^2 := by simp [nodes,card_product,sq]
  have h := avg_change (nodes q) (fun j => powerTest H β (poly D a) t (point q j)) (fun _ => 0)
    (by norm_num : (0:ℝ) ≤ 4) (fun z _ => by
      rw [sub_zero,power_norm]
      nlinarith [Translate.small hH hs β t (point q z),norm_nonneg (meanShift H β (poly D a) t (point q z))])
  rw [hn,← quadrature,grid_mean hq,sum_const_zero,zero_div,sub_zero,Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

end Lumen.ContinuousTime
end
