import FIRanks

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Intervals
open Finset Real Lumen.KL Lumen.NearVertex
open scoped BigOperators Classical
variable {i j m : ℕ} {u v : ℤ} {R N ξ w K : ℝ}

def baseCost (m : ℕ) (R w K : ℝ) := (2704+16224*harmonic m)/(w^2*R*K)

theorem far (s : Scales m R N w K) (hk : Shell K u v) (hv : Vertex u v) (ξ : ℝ) :
    (∑ i ∈ leftSet m w (center u v), energy R N ξ w u v i) +
    (∑ i ∈ rightSet m w (center u v), energy R N ξ w u v i) ≤
      16224*harmonic m/(w^2*R*K) := by
  refine (add_le_add (left_bound s hk hv ξ) (right_bound s hk hv ξ)).trans_eq ?_
  ring

theorem per_mode {T : ℝ} (s : Scales m R N w K) (hk : Shell K u v)
    (ht : Vertex u v → ∀ i ∈ range m, start w i-w ≤ center u v ∧ center u v ≤ start w i+2*w →
      ‖average R N ξ (start w i) w u v‖ ≤ T) :
    ∑ i ∈ range m, energy R N ξ w u v i ≤ baseCost m R w K + 36*w*T^2 := by
  have hr := s.hr
  have hp := s.hk
  have hw := s.hw
  unfold baseCost
  rw [add_div]
  by_cases hv : Vertex u v
  · rw [decompose hw m (center u v)]
    refine add_le_add ((far s hk hv ξ).trans (le_add_of_nonneg_left (by positivity))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (middle_weight s.hn hw s.hm s.hnw ξ (center u v)) (sq_nonneg T))
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (ht hv i h1 ⟨h2.le,h3.le⟩) 2) (weight_nonneg _ _ _ _)
  have hh := harmonic_nonneg m
  exact (exterior s hk hv ξ).trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))

/-- The vertex hypothesis is required only for the resonance exception. -/
theorem mode_off {D δ : ℝ} (s : Scales m R N w K) (hk : Shell K u v)
    (hb : R/N ≤ 1) (hD : 1 ≤ D) (hd : δ = min (R/N) (1/D))
    (he : 24*(R/N)*K*w^2 ≤ δ)
    (ho : ¬(Vertex u v ∧ Resonance (R/N) δ u v)) (ξ : ℝ) :
    ∑ i ∈ range m, energy R N ξ w u v i ≤ baseCost m R w K + 36*w*(4*D/(R*w))^2 := by
  have hr := s.hr
  have hw := s.hw
  exact per_mode s hk fun hv _ _ hx =>
    near_off hr s.hn hw s.hnw hb hD hd hv.1 hk hv.2 hx he (fun h => ho ⟨hv,h⟩) ξ

theorem mode_cubic {a : ℝ} (s : Scales m R N w K) (hk : Shell K u v)
    (ha : 0 < a) (he : R*K*a^3 = 1) (hd : 96*(R/N)*K*w^2 ≤ 1) (ξ : ℝ) :
    ∑ i ∈ range m, energy R N ξ w u v i ≤ baseCost m R w K + 36*w*(57*a/w)^2 := by
  have hw := s.hw
  exact per_mode s hk fun hv _ _ hx =>
    near_cubic s.hr s.hn hw s.hnw s.hk ha he hv.1 hk hv.2 hx hd ξ

end Lumen.Intervals
end
