import CTWeights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousTime
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ}

theorem absorb {X G : ℝ} (s : Scale X G R D M) (hn : R ≤ N) :
    16/(N * width M) ≤ (G^5)⁻¹ := by
  have hx := s.x_pos
  have hg := s.g_pos
  have hp := s.count_pos
  have hN := s.r_pos.trans_le hn
  have he : 64 ≤ G^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) s.hg 2]
  have hm : 64*(M:ℝ)*G^5 ≤ N := calc
    _ ≤ G^2 * (X*G^3) * G^5 := by
      have := s.count
      gcongr
    _ = X*G^10 := by ring
    _ ≤ X^3*G^36 := by
      have h1 : X ≤ X^3 := by simpa using pow_le_pow_right₀ s.hx (by decide : 1 ≤ (3:ℕ))
      exact mul_le_mul h1 (pow_le_pow_right₀ s.one_le_g (by decide)) (by positivity) (by positivity)
    _ ≤ N := s.hr.trans hn
  rw [width]
  field_simp
  linarith only [hm]

theorem combined {X G : ℝ} (s : Scale X G R D M) (hn : R ≤ N)
    (h : H*|β| ≤ G⁻¹) :
    Sampled.cost D H β (width M) + 4*(G^5)⁻¹ + 16/(N*width M) ≤
      (512*π+1)*(G^3)⁻¹ := by
  have hg := s.g_pos
  have he : 5*(G^5)⁻¹ ≤ (G^3)⁻¹ := by
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num) s.hg 2]
  linarith only [scaled_cost s h,absorb s hn,he]

theorem total (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (h : H*|β| ≤ (b:ℝ)^(-(γ*i))) :
    let w := width (cells b i c γ)
    Sampled.cost (cutoff b i c γ) H β w + 4*(b:ℝ)^(-5*γ*i) + 16/(N*w) ≤
      (512*π+1)*(b:ℝ)^(-3*γ*i) := by
  have h1 := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  have h2 := (lt_min_iff.mp hgap).2
  have hc' : c ≤ 1 := by linarith only [h2,hγ]
  have hi' : 4 ≤ γ*i := by linarith only [h1]
  have s := record_scale hb hc.le hc' (by linarith only [h2,hγ] : 36*γ ≤ 1-4*c) hi'
  have hp := Nat.cast_nonneg (α:=ℝ) b
  rw [rpow_neg hp] at h
  have he := combined s (sample_size hb hc.le hc' hγ.le hi' hid hN) h
  rw [← rpow_mul_natCast hp,← rpow_neg hp,
    show -(γ*(i:ℝ)*↑(5:ℕ)) = -5*γ*i by push_cast; ring,
    ← rpow_mul_natCast hp,← rpow_neg hp,
    show -(γ*(i:ℝ)*↑(3:ℕ)) = -3*γ*i by push_cast; ring] at he
  exact he

end Lumen.ContinuousTime
end
