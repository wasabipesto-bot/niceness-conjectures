import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Lumen.FourBridge

/-- Reindexing h-i = l+km, u = i-k at b = m+1. -/
theorem aliases (m l k i h : ℤ) (rel : h-i = l+k*m) :
    h = l+(i-k)+k*(m+1) ∧ (m+1)*i-h = m*(i-k)-l := by
  constructor <;> nlinarith

/-- Reduced representative x in [0,1], s = sin(πx)/π.
    The first and third terms use the same multiplier, and so do
    the second and fourth. This identity allows either starting parity. -/
theorem split_mass (x s a b : ℝ) :
    a*((2-x+s)/4) + b*((2-(x+1)-s)/4) +
    a*((2-(2-x)-s)/4) + b*((2-(1-x)+s)/4) = (a+b)/2 := by ring

theorem parity_gain (c : ℝ) (hc : 2*c^2 = 1) : (1+c)/2 < 0.854 := by
  nlinarith [sq_nonneg (c-0.708)]

/-- Polynomial step in the unscaled sine-squared mass bound. -/
theorem majorant (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    2*(1-1.43*t^2) ≤ 1.16*(1-t^2)*(2-t) := by
  have h₁ : 0.48*t-0.128 ≤ t^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (t-0.4)) (show 0 ≤ t+0.8 by linarith)]
  have h₂ : 0 ≤ (0.5-t)*(0.3332-0.54*t) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [h₁, h₂]

#print axioms aliases
#print axioms split_mass
#print axioms parity_gain
#print axioms majorant
end Lumen.FourBridge
