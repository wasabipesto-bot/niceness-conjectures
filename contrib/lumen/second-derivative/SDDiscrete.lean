import SDBands

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

theorem floors (hv : 0 ≤ V) (hs : Span n V d) :
    (#((range n).image fun j => ⌊d j⌋):ℝ) ≤ V+2 := by
  let A := (range n).image fun j => ⌊d j⌋
  change (#A:ℝ) ≤ _
  rcases A.eq_empty_or_nonempty with he | he
  · rw [he,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨x,hx,h1⟩ := mem_image.mp (A.min'_mem he)
  obtain ⟨y,hy,h2⟩ := mem_image.mp (A.max'_mem he)
  have hh : A ⊆ Icc (A.min' he) (A.max' he) :=
    fun _ hj => mem_Icc.mpr ⟨min'_le _ _ hj,le_max' _ _ hj⟩
  have hk := min'_le A _ (A.max'_mem he)
  refine (Nat.cast_le.mpr (card_le_card hh)).trans ?_
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),← h1,← h2]
  push_cast
  linarith only [Int.floor_le (d y),Int.lt_floor_add_one (d x),
    hs y (mem_range.mp hy) x (mem_range.mp hx)]

theorem charged (hp : 0 < μ) (hu : μ ≤ 1/4) (hv : 0 ≤ V)
    (hg : Gaps n μ (inc f)) (hs : Span n V (inc f)) :
    ‖∑ j ∈ range n, wave (f j)‖ ≤ (V+2)*(4/√μ) := by
  have hd := Real.sqrt_pos_of_pos hp
  have hd' : √μ ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  let A := (range n).image fun j => ⌊inc f j⌋
  have h := sum_fiberwise_of_maps_to (s:=range n) (t:=A) (g:=fun j => ⌊inc f j⌋)
    (fun _ hj => mem_image_of_mem _ hj) (fun j => wave (f j))
  rw [← h]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (4/√μ)
    (fun a _ => band a hp hd hd' (Real.sq_sqrt hp.le) hg)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (floors hv hs) (by positivity)

/-- Exactly n samples, hence n−1 differences. -/
theorem discrete (hp : 0 < μ) (hu : μ ≤ 1/4) (hv : 0 ≤ V)
    (hg : Gaps (n-1) μ (inc f)) (hs : Span (n-1) V (inc f)) :
    ‖∑ j ∈ range n, wave (f j)‖ ≤ 1+(V+2)*(4/√μ) := by
  cases n with
  | zero =>
    rw [range_zero,sum_empty,norm_zero]
    positivity
  | succ k =>
    rw [sum_range_succ,add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ (charged hp hu hv hg hs))
    exact (unit_wave _).le

end Lumen.Second
end
