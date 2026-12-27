import Selection
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/- Contributor: Lumen, model GPT-6
   Interface to the selection and the pooled error. -/
namespace Lumen.Retention
open Finset

private theorem clear_aux {R W : ℝ} (hr : 0 < R) (hw : 0 < W) (a m z : ℝ)
    (h : |6*m*(W*a)/(W*R^210) - z| ≤ 1/R^100) :
    6*m*a ≤ z*R^210+R^110 ∧ z*R^210 ≤ 6*m*a+R^110 := by
  rw [show 6*m*(W*a) = W*(6*m*a) by ring, mul_div_mul_left _ _ hw.ne'] at h
  have h' := (mul_le_mul_of_nonneg_right (abs_le.mp h).2 (show 0 ≤ R^210 by positivity))
  have h'' := (mul_le_mul_of_nonneg_right (abs_le.mp h).1 (show 0 ≤ R^210 by positivity))
  have hh : (1/R^100)*R^210 = R^110 := by
    rw [show R^210 = R^100*R^110 by ring, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity), one_mul]
  rw [sub_mul, div_mul_cancel₀ _ (by positivity), hh] at h'
  rw [neg_mul, sub_mul, div_mul_cancel₀ _ (by positivity), hh] at h''
  constructor <;> linarith only [h',h'']

set_option maxRecDepth 4096 in
theorem clear_selection {R W a m : ℕ} {z : ℤ} (hr : 4 ≤ R) (hw : 0 < W)
    (h : |6*(m:ℝ)*(W*(a:ℝ))/(W*(R:ℝ)^210) - z| ≤ 1/(R:ℝ)^100) :
    6*m*a ≤ z.toNat*R^210+R^110 ∧ z.toNat*R^210 ≤ 6*m*a+R^110 := by
  have hr0 : 0 < (R:ℝ) := by positivity
  have hx := clear_aux hr0 (show 0 < (W:ℝ) by positivity) a m z h
  have hz : 0 ≤ z := by
    by_contra! hn
    have hn' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have aux := mul_le_mul_of_nonneg_right hn' (show 0 ≤ (R:ℝ)^210 by positivity)
    have hp : (R:ℝ)^110 < (R:ℝ)^210 :=
      by exact_mod_cast (show R^110 < R^210 from Nat.pow_lt_pow_right (by omega) (by decide))
    linarith only [hx.1, aux, hp, show 0 ≤ 6*(m:ℝ)*a by positivity]
  rw [← Int.toNat_of_nonneg hz] at hx
  exact_mod_cast hx

/-- With P = W R^210, the normalized pool loss beyond its main term
    is bounded by 58/R. -/
theorem pooled {R W : ℕ} (hr : 4 ≤ R) (hw : 0 < W) (m : ℕ → ℕ) (z : ℕ → ℤ)
    (cap : ∀ a < R^210, 0 < m a ∧ m a ≤ R^100)
    (approx : ∀ a < R^210, |6*(m a:ℝ)*(W*(a:ℝ))/(W*(R:ℝ)^210) - z a| ≤ 1/(R:ℝ)^100) :
    let B := ((range (R^210)).filter (fun a => ¬ keep R (m a))).card
    let D := ((range (R^25)).filter (fun d => d < R^20 ∨ ¬ keep R d)).card
    2*(W:ℝ)*B/(W*(R:ℝ)^210) + 2*(D:ℝ)/(R:ℝ)^25 ≤ 58/(R:ℝ) := by
  intro B D
  have hr0 : 0 < (R:ℝ) := by positivity
  have hB : (B:ℝ) ≤ 24*(R:ℝ)^209 := by
    exact_mod_cast discard_count hr m (fun a => (z a).toNat) cap
      (fun a ha => clear_selection hr hw (approx a ha))
  have hD : (D:ℝ) ≤ 5*(R:ℝ)^24 := by
    exact_mod_cast shift_count (show 0 < R by omega)
  have ha : 2*(W:ℝ)*B/(W*(R:ℝ)^210) ≤ 48/(R:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hr0).mpr
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(W:ℝ)*R by positivity)]
  have hd : 2*(D:ℝ)/(R:ℝ)^25 ≤ 10/(R:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hr0).mpr
    linarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*(R:ℝ) by positivity)]
  exact (add_le_add ha hd).trans_eq (by rw [← add_div]; norm_num)

theorem small_rate {R y : ℝ} (hy : 1/R ≤ y^4) (hy' : y^2 ≤ 1) :
    4*(32/R + 128*(3*y^2 + 58/R)) ≤ (1000*y)^2 := by
  have t : 1/R ≤ y^2 := hy.trans (by nlinarith only [mul_le_mul_of_nonneg_left hy' (sq_nonneg y)])
  rw [show 32/R = 32*(1/R) by ring, show 58/R = 58*(1/R) by ring]
  linarith only [t, sq_nonneg y]

end Lumen.Retention
