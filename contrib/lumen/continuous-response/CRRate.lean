import CRBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousResponse
open Finset Real MeasureTheory Lumen.NearVertex Lumen.HighLag Lumen.Translate
open scoped BigOperators Classical
variable {n H : ℕ} {N ξ β K a : ℝ} {k : ℤ × ℤ} {f : ℝ → ℝ}

open Lumen.Translated
variable {G : ℝ}

theorem length_term (hg : 16 ≤ G) (hb : 0 < β) (hs : G^5*β ≤ 1)
    (hl : 1 ≤ 2*G*((H:ℝ)*β)) (hH : 0 < H) : 1/(H:ℝ) ≤ 2/G^4 := by
  have gp : 0 < G := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < G*β by positivity)
  linarith only [hl,hs]

theorem oscillation_term (hg : 16 ≤ G) (hb : 0 < β)
    (hl : 1 ≤ 2*G*((H:ℝ)*β)) (hk : 2*G^14 ≤ K) :
    832/√(H*β*K) ≤ 1/G^4 := by
  have gp : 0 < G := by linarith
  have he : (832:ℝ)^2 ≤ G^5 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hg 5]
  have hu : (832*G^4)^2 ≤ H*β*K := by
    calc
      _ ≤ G^13 := by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right he (sq_nonneg (G^4))).trans_eq (by ring)
      _ ≤ H*β*K := by
        linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg gp.le 13),
          mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (H:ℝ)*β)]
  have ht : 0 < (H:ℝ)*β*K := lt_of_lt_of_le (by positivity) hu
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  simpa only [sqrt_sq (by positivity : 0 ≤ 832*G^4)] using sqrt_le_sqrt hu

theorem rate (hg : 16 ≤ G) (hb : 0 < β) (hs : G^5*β ≤ 1)
    (hk : 2*G^14 ≤ max |(k.1:ℝ)| |(k.2:ℝ)|) :
    continuousPower (steps G β) β k ≤ 3/G^4 := by
  have gp : 0 < G := by linarith
  obtain ⟨hl,_,hH⟩ := steps_lower hg hb hs
  have hp := lt_of_lt_of_le (by positivity) hk
  exact (bound hb hp hH rfl).trans ((add_le_add (length_term hg hb hs hl hH)
    (oscillation_term hg hb hl hk)).trans_eq (by ring))

end Lumen.ContinuousResponse
end
