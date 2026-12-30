import NVWindow
import NVOff
import NVCubic

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

variable {x D : ℝ}

theorem off_factor (hr : 0 < R) (hn : 0 < N) (hw : 0 < w) (hb : R/N ≤ 1)
    (hD : 1 ≤ D) (hd : δ = min (R/N) (1/D)) :
    2*(4/(π*δ))/(N*w) ≤ 4*D/(R*w) := by
  have hp : 0 < D := by linarith only [hD]
  have hδ : 0 < δ := by rw [hd]; positivity
  have he : R/N ≤ D*δ := by
    rcases le_total (R/N) (1/D) with h | h
    · rw [hd,min_eq_left h]
      exact le_mul_of_one_le_left (by positivity) hD
    · rw [hd,min_eq_right h,mul_one_div,div_self hp.ne']
      exact hb
  have h1 := (div_le_iff₀ hn).mp he
  have h2 := mul_le_mul_of_nonneg_right Real.two_le_pi
    (show 0 ≤ D*δ*N by positivity)
  field_simp
  linarith only [h1,h2]

/-- Take D = K^(1/3) to recover the nonresonant estimate of §2.3. -/
theorem near_off (hr : 0 < R) (hn : 0 < N) (hw : 0 < w) (hnw : 2 ≤ N*w)
    (hb : R/N ≤ 1) (hD : 1 ≤ D) (hd : δ = min (R/N) (1/D))
    (hv : v ≠ 0) (hK : K ≤ max |(u:ℝ)| |(v:ℝ)| ∧ max |(u:ℝ)| |(v:ℝ)| < 2*K)
    (hc : 1/4 ≤ center u v ∧ center u v ≤ 1)
    (hx : x-w ≤ center u v ∧ center u v ≤ x+2*w)
    (he : 24*(R/N)*K*w^2 ≤ δ) (ho : ¬Resonance (R/N) δ u v) (ξ : ℝ) :
    ‖average R N ξ x w u v‖ ≤ 4*D/(R*w) := by
  have hp : 0 < D := by linarith only [hD]
  have hδ : 0 < δ := by rw [hd]; positivity
  have h := off_resonance hr hn hv (shell_bounds hv hK hc).2 hδ he ho
    (window_consecutive ξ N x w) (window_close hn hx ξ)
  exact (normalize hn hw hnw h).trans (off_factor hr hn hw hb hD hd)

/-- The cubic estimate for the average also applies on the boundary of (3). -/
theorem near_cubic (hr : 0 < R) (hn : 0 < N) (hw : 0 < w) (hnw : 2 ≤ N*w)
    (hk : 0 < K) (ha : 0 < a) (he : R*K*a^3 = 1)
    (hv : v ≠ 0) (hK : K ≤ max |(u:ℝ)| |(v:ℝ)| ∧ max |(u:ℝ)| |(v:ℝ)| < 2*K)
    (hc : 1/4 ≤ center u v ∧ center u v ≤ 1)
    (hx : x-w ≤ center u v ∧ center u v ≤ x+2*w)
    (hd : 96*(R/N)*K*w^2 ≤ 1) (ξ : ℝ) :
    ‖average R N ξ x w u v‖ ≤ 57*a/w := by
  obtain ⟨hl,hu⟩ := shell_bounds hv hK hc
  have h := cubic hr hn hk ha hv hl hu he hd
    (window_consecutive ξ N x w) (window_close hn hx ξ)
  have hm : 2 ≤ N*a := by
    by_contra! hlt
    have h1 := mul_le_mul_of_nonneg_left (short_radius hn ha he hd hlt.le) hn.le
    linarith only [hnw,hlt,h1]
  refine (normalize hn hw hnw h).trans ?_
  field_simp
  linarith only [hm]

end Lumen.NearVertex
end
