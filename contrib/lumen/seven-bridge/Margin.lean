import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Lumen.SevenBridge

/-- The actual floors of the widths and the usable arc. -/
theorem widths (P : ℤ) (h : P ≥ 2285715) :
    let H := 16*P/1000
    let S := 349*P/1000
    let R := 124*P/1000
    15999*P < 1000000*H ∧ 348999*P < 1000000*S ∧
    123999*P < 1000000*R ∧ 2000*R < 249*P-8000 ∧ 1511^2 < P := by
  dsimp
  omega

/-- With t = √P, this is positivity of the weighted count
    after charging eight exceptional pairs. -/
theorem rectangle (H S R M t : ℝ) (ht : 1511 ≤ t)
    (hH : 0.015999*t^2 ≤ H) (hS : 0.348999*t^2 ≤ S)
    (hR : 0 < R) (hM : 0.120 ≤ M) :
    (t+8)*H*S*R < (H^2/t^2)*S^2*R*M := by
  have tp : 0 < t := by linarith
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have sp : 0 < S := lt_of_lt_of_le (by positivity) hS
  have b₁ := mul_le_mul hH hS (by positivity) hp.le
  have b₂ := mul_le_mul b₁ hM (by norm_num) (by positivity)
  have b₃ : t+8 < 0.015999*0.348999*0.120*t^2 := by
    nlinarith [sq_nonneg (t-1511)]
  have b₄ : (t+8)*t^2 < H*S*M := by
    nlinarith only [b₂, mul_lt_mul_of_pos_right b₃ (show 0 < t^2 by positivity)]
  have b₅ := mul_lt_mul_of_pos_right b₄ (show 0 < H*S*R by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by positivity : 0 < t^2)).mpr
  nlinarith only [b₅]

#print axioms widths
#print axioms rectangle
end Lumen.SevenBridge
