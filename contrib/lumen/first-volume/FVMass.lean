import FVEvent

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstVolume
open Real Finset Lumen.FirstClean Lumen.FirstMass Lumen.CurvedUnits
open scoped Classical
variable {b : ℕ} {e f : ℕ ⊕ ℕ} {Z D : Finset ℕ} {B x y t : ℝ}

open MeasureTheory
open Lumen.GridStart (finite_volume fraction)

theorem interval_mass (hb : 10000 ≤ B) (hi : e ∈ pool B) :
    1/(4*B) ≤ volume.real (interval B e) := by
  rw [interval,Real.volume_real_Ico]
  exact (length_bound hb hi).le.trans (le_max_left _ _)

theorem mass_sum (hb : 10000 ≤ (b:ℝ)) (Z : Finset ℕ) :
    (#(clean b (omitted b Z)):ℝ)*(1/(4*(b:ℝ))) ≤
      volume.real (Lumen.GridStart.clean b 1 Z) := by
  let s := clean b (omitted b Z)
  have sub (i) (hi : i ∈ s) := inside hb hi
  have hsub : (⋃ i ∈ s, interval b i) ⊆ Lumen.GridStart.clean b 1 Z :=
    Set.iUnion₂_subset sub
  have hd : (↑s : Set (ℕ ⊕ ℕ)).PairwiseDisjoint (interval b) := by
    intro i hi j hj he
    exact disjoint hb (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
  refine le_trans ?_ (measureReal_mono hsub (finite_volume fun _ h => h.1))
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico)
    (fun i hi => finite_volume fun _ ht => (sub i hi ht).1)]
  have h : (∑ _i ∈ s, (1/(4*(b:ℝ)))) ≤ ∑ i ∈ s, volume.real (interval b i) :=
    sum_le_sum fun _ hi => interval_mass hb (mem_filter.mp hi).1
  rwa [sum_const,nsmul_eq_mul] at h

theorem volume_lower (hb : threshold ≤ (b:ℝ)) (hz : (#(omitted b Z):ℝ) ≤ 3/10*b) :
    3/800 ≤ volume.real (Lumen.GridStart.clean b 1 Z) := by
  have hp : (0:ℝ) < b := by linarith only [large hb]
  have he := mul_le_mul_of_nonneg_right (clean_count hb hz)
    (by positivity : (0:ℝ) ≤ 1/(4*(b:ℝ)))
  refine le_trans ?_ (he.trans (mass_sum (large hb) Z))
  exact le_of_eq (by field_simp; ring)

theorem first_fraction (hb : threshold ≤ (b:ℝ)) (hz : (#(omitted b Z):ℝ) ≤ 3/10*b) :
    1/132 ≤ fraction b 1 Z := by
  rw [fraction,le_div_iff₀ (by norm_num)]
  linarith only [volume_lower hb hz]

end Lumen.FirstVolume
end
