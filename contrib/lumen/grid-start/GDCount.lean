import GDPartition

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

theorem discrepancy (hb : 0 < b) (hn : 0 < N) (T : ℕ) (Z : Finset ℕ) (ξ : ℝ) :
    |(#(good b T Z N ξ):ℝ) - N * volume.real (clean b T Z)| ≤ 2*(b:ℝ)^T-1 := by
  rw [total_count hb hn,total_volume hb,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ range (2*b^T-1), (1:ℝ) := by
      refine sum_le_sum fun k _ => ?_
      exact interval_error hn (connected hb T Z k) (fun _ hx => hx.1.1) fun _ => mem_points hn
    _ = _ := by
      have hp : 0 < b^T := by positivity
      rw [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega)]
      push_cast
      rfl

def fraction (b T : ℕ) (Z : Finset ℕ) := volume.real (clean b T Z) / (99/200)

theorem fraction_bounds (b T : ℕ) (Z : Finset ℕ) :
    0 ≤ fraction b T Z ∧ fraction b T Z ≤ 1 := by
  have hs : clean b T Z ⊆ band := fun _ ht => ht.1
  have h := measureReal_mono hs (finite_volume (Set.Subset.refl band))
  rw [band,Real.volume_real_Ico] at h
  unfold fraction
  refine ⟨div_nonneg measureReal_nonneg (by norm_num),(div_le_one (by norm_num)).mpr ?_⟩
  exact h.trans (by norm_num)

theorem band_error (hn : 0 < N) (ξ : ℝ) :
    |(#(wide N ξ):ℝ) - N*(99/200)| ≤ 1 := by
  have he : volume.real band = 99/200 := by rw [band,Real.volume_real_Ico]; norm_num
  rw [← he]
  exact interval_error hn Set.ordConnected_Ico (Set.Subset.refl band) fun _ => mem_wide hn

end Lumen.GridStart
end
