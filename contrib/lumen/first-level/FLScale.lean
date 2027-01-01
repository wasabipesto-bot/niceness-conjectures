import PIAll

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstLevel
open Finset Real Lumen.KL Lumen.ParentPhases Lumen.PhaseIntervals
open scoped Classical ComplexConjugate
variable {q A b h σ t l : ℝ} {n T : ℕ}

theorem control (hb : 0 < b) (ht : 0 < T) (hl : 1 ≤ |h|) (hu : |h| ≤ (T:ℝ)^2) :
    4*80*b*√(|h| /b/5) + 9/√(|h| /b/5) ≤ 350*T*√b := by
  let μ := |h| /b/5
  have hh := zero_lt_one.trans_le hl
  have hp : 0 < μ := by unfold μ; positivity
  have hμ : b*μ = |h| /5 := by
    unfold μ
    field_simp
  have h1 : √b * √μ ≤ T := by
    rw [← Real.sqrt_mul hb.le]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by linarith only [hh,hu,hμ]⟩
  have h2 : 1/3 ≤ √b * √μ := by
    rw [← Real.sqrt_mul hb.le]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hμ,hl])
  have h3 : 9/√μ ≤ 27*√b := by
    rw [div_le_iff₀ (by positivity : 0 < √μ)]
    linarith only [h2]
  have h4 : b*√μ ≤ √b*T := by
    have hv := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg b)
    rwa [← mul_assoc,Real.mul_self_sqrt hb.le] at hv
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  have h5 := mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg b)
  change 4*80*b*√μ + 9/√μ ≤ 350*T*√b
  linarith only [h3,h4,h5,Real.sqrt_nonneg b]

theorem large_scale (ht : 0 < T) (hb : (700*(T:ℝ)^4)^2 ≤ b) :
    8 ≤ b ∧ (2*(T:ℝ)^2)*(350*T*√b) ≤ b/T := by
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  have h4 := one_le_pow₀ hT (n:=4)
  have h8 : 8 ≤ b := by
    have he : (700:ℝ) ≤ 700*(T:ℝ)^4 := by linarith
    linarith only [pow_le_pow_left₀ (by norm_num) he 2,hb]
  refine ⟨h8,?_⟩
  have hp : 0 ≤ b := by linarith
  have hs := (Real.le_sqrt (by positivity) hp).mpr hb
  have he := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg b)
  rw [Real.mul_self_sqrt hp] at he
  rw [le_div_iff₀ (by positivity : 0 < (T:ℝ))]
  linarith only [he]

end Lumen.FirstLevel
end
