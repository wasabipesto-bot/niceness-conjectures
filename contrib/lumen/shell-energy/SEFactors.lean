import SECombine

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ShellEnergy
open Finset Real Lumen.Intervals Lumen.NearVertex
open scoped BigOperators Classical
variable {K m : ℕ} {D Q R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

theorem band_le (hK : 0 < K) (hs : S ⊆ band K) : (#S:ℝ) ≤ 12*(K:ℝ)^2 := by
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [band_card hK]
  exact sub_le_self _ (by positivity)

theorem three_counts (s : Data m K R N w D Q) (hs : S ⊆ band K) (ξ : ℝ) :
    mass m R N ξ w S ≤
      12*(K:ℝ)^2*baseCost m R w K +
      12*(K:ℝ)^2*(36*w*(4*D/(R*w))^2) +
      525*π^2*D^5*(36*w*(57*(1/(Q*D))/w)^2) := by
  have hr := s.scales.hr
  have hn := s.scales.hn
  have hw := s.scales.hw
  have hh := harmonic_nonneg m
  refine (split_bound s hs ξ).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (band_le s.posK hs) (by unfold baseCost; positivity)
  · exact mul_le_mul_of_nonneg_right
      (band_le s.posK ((filter_subset _ _).trans hs)) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (exceptional_card s.posK s.oneD s.cubeK (div_pos hr hn) s.beta hs) (by positivity)

/-- The coefficient of K. The dependence on the shell enters only through D = K^(1/3). -/
def rate (m : ℕ) (R w D Q : ℝ) :=
  (32448 + 194688*harmonic m)/(w^2*R) + 6912*D^5/(w*R^2) + 61406100*π^2/(w*Q^2)

theorem base_part (s : Data m K R N w D Q) :
    12*(K:ℝ)^2*baseCost m R w K = K*((32448 + 194688*harmonic m)/(w^2*R)) := by
  have hk := s.scales.hk
  have hr := s.scales.hr
  have hw := s.scales.hw
  unfold baseCost
  field_simp
  ring

theorem off_part (s : Data m K R N w D Q) :
    12*(K:ℝ)^2*(36*w*(4*D/(R*w))^2) = K*(6912*D^5/(w*R^2)) := by
  have hr := s.scales.hr
  have hw := s.scales.hw
  rw [← s.cubeK]
  field_simp
  ring

theorem cubic_part (s : Data m K R N w D Q) :
    525*π^2*D^5*(36*w*(57*(1/(Q*D))/w)^2) = K*(61406100*π^2/(w*Q^2)) := by
  have hq := s.posQ
  have hd : 0 < D := by linarith only [s.oneD]
  have hw := s.scales.hw
  rw [← s.cubeK]
  field_simp
  ring

theorem shell_mass (s : Data m K R N w D Q) (hs : S ⊆ band K) (ξ : ℝ) :
    mass m R N ξ w S ≤ K * rate m R w D Q := by
  refine (three_counts s hs ξ).trans_eq ?_
  rw [base_part s,off_part s,cubic_part s,rate,mul_add,mul_add]

theorem rate_mono {E : ℝ} (hr : 0 < R) (hw : 0 < w) (hd : 0 ≤ D) (h : D ≤ E) :
    rate m R w D Q ≤ rate m R w E Q := by
  unfold rate
  exact add_le_add_left (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 5) (by norm_num)) (by positivity)) _) _

theorem rate_nonneg (m : ℕ) (hr : 0 < R) (hw : 0 < w) (hd : 0 ≤ D) (Q : ℝ) :
    0 ≤ rate m R w D Q := by
  have hh := harmonic_nonneg m
  unfold rate
  positivity

end Lumen.ShellEnergy
end
