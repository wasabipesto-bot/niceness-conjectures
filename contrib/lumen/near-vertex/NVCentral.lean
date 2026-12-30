import NVGeometry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

/-- The +1 is kept even when the radius is smaller than a grid step. -/
theorem cardinality {c : ℝ} (hn : 0 < N) (ha : 0 < a)
    (hc : ∀ j ∈ s, |sample ξ N j - c| ≤ a) :
    (#s:ℝ) ≤ 1+2*N*a := by
  rcases s.eq_empty_or_nonempty with rfl | he
  · rw [card_empty,Nat.cast_zero]
    positivity
  let l := s.min' he
  let r := s.max' he
  have hl : l ∈ s := min'_mem _ _
  have hr : r ∈ s := max'_mem _ _
  have hlr : l ≤ r := min'_le s _ hr
  have ht : s ⊆ Icc l r := fun _ hj => mem_Icc.mpr ⟨min'_le s _ hj,le_max' s _ hj⟩
  have h1 := (abs_le.mp (hc l hl)).1
  have h2 := (abs_le.mp (hc r hr)).2
  have hh : ((r:ℝ)-l)/N ≤ 2*a := by
    unfold sample at h1 h2
    rw [show ((r:ℝ)-l)/N = (r+ξ)/N-(l+ξ)/N by ring]
    linarith only [h1,h2]
  refine (Nat.cast_le.mpr (card_le_card ht)).trans ?_
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith only [(div_le_iff₀ hn).mp hh]

theorem central (hn : 0 < N) (ha : 0 < a)
    (hc : ∀ j ∈ s, |sample ξ N j - center u v| ≤ a) (R : ℝ) :
    ‖∑ j ∈ s, term R N ξ u v j‖ ≤ 1+2*N*a := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [term,unit_wave,sum_const,nsmul_eq_mul,mul_one] using cardinality hn ha hc

theorem short_radius (hn : 0 < N) (ha : 0 < a) (he : R*K*a^3 = 1)
    (hs : 96*(R/N)*K*w^2 ≤ 1) (hm : N*a ≤ 2) :
    2*w ≤ a := by
  have h1 : 96*R*K*w^2 ≤ N := by
    rw [show 96*(R/N)*K*w^2 = 96*R*K*w^2/N by ring,div_le_iff₀ hn,one_mul] at hs
    exact hs
  have h2 : 96*w^2 ≤ N*a^3 := by
    calc
      _ = 96*R*K*w^2*a^3 := by
        rw [show 96*R*K*w^2*a^3 = 96*w^2*(R*K*a^3) by ring,he,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  apply le_of_sq_le_sq _ ha.le
  linarith only [h2,mul_le_mul_of_nonneg_right hm (sq_nonneg a),sq_nonneg w]

end Lumen.NearVertex
end
