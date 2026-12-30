import VSGeometry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shell
open Finset Real Lumen.Fejer
open scoped BigOperators Classical
variable {K : ℕ} {R β : ℝ} {u v : ℤ}

variable {H : ℕ} {L : ℝ}

theorem cutoff (hR : 20 ≤ R) :
    ∃ H : ℕ, 0 < H ∧ R ≤ 20*H ∧ 10*H ≤ R ∧ 2*min β (1/R) ≤ 1/(2*H) := by
  let H := ⌊R/10⌋₊
  have ha : (H:ℝ) ≤ R/10 := Nat.floor_le (by linarith)
  have hb : R/10 < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : 0 < (H:ℝ) := by linarith
  have hr : 0 < R := by linarith
  refine ⟨H,by exact_mod_cast hh,by linarith,by linarith,?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right β (1/R)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ hr (by positivity)]
  linarith

theorem curvature (hr : 0 < R) (he : R^3 = K)
    (hb : 1/R ≤ β) (hb' : β ≤ 1) (hu : Resonant K R β u v) :
    let L := 2*β/(3*|(v:ℝ)|)
    L*R^3 ≤ 2 ∧ 1 ≤ 3*R*L*R^3 := by
  obtain ⟨hv,h1,h2⟩ := denominator hu
  have hv' : 0 < |(v:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hv)
  have h3 := (div_le_iff₀ hr).mp hb
  dsimp only
  rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_div_assoc,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg K)]
  · linarith only [h2,mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg K)]

theorem roots (hR : 1 ≤ R) (ha : R ≤ 20*H) (hb : 10*H ≤ R)
    (hl : 0 < L) (h1 : L*R^3 ≤ 2) (h2 : 1 ≤ 3*R*L*R^3) :
    1/(8*R^2) ≤ √(H*L) ∧ √(H*L) ≤ 1/R := by
  have hr : 0 < R := by linarith
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ L*R^3)
    have h4 := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (H:ℝ)*L*R^3)
    linarith only [h2,h3,h4,show 0 ≤ (H:ℝ)*L*R^3 by positivity]
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [h1,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ L*R^2)]

end Lumen.Shell
end
