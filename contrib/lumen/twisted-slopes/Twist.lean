import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6. Ingredients of issue 177. -/
namespace Lumen.Twist

def poly (a b c e n : ℝ) : ℝ := a*n^3 + b*n^2 + c*n + e

/-- The polynomial twist gives an affine-in-n correction to the r coefficient. -/
theorem shift (a b c e n d h r : ℝ) :
    poly a b c e (n+d*(r+h)) - poly a b c e (n+d*r) =
      3*a*d^3*h*r^2 + (6*a*d^2*h*n + 3*a*d^3*h^2 + 2*b*d^2*h)*r +
      (poly a b c e (n+d*h) - poly a b c e n) := by
  unfold poly
  ring

/-- Given x,y as changes in W*z², clear all denominators in
the mixed difference of the inverse branch. -/
theorem curvature (A B C D W x y : ℝ)
    (h₁ : W*(B^2-A^2) = x) (h₂ : W*(D^2-C^2) = x)
    (h₃ : W*(C^2-A^2) = y) (h₄ : W*(D^2-B^2) = y) :
    (B+C-A-D)*W^2*(A+B)*(C+D)*(A+C)*(B+D) =
      x*y*(A+B+C+D) := by
  have step : (B+C-A-D)*W*(A+B)*(C+D) = x*((C-A)+(D-B)) := by
    linear_combination (C+D)*h₁ - (A+B)*h₂
  have step' : ((C-A)+(D-B))*W*(A+C)*(B+D) = y*(A+B+C+D) := by
    linear_combination (B+D)*h₃ + (A+C)*h₄
  linear_combination W*(A+C)*(B+D)*step + x*step'

/-- The two block cross terms after scaling by D times G,
where G = b^(i₁-i₀) is a multiple of D. -/
def block (G x y u v : ℤ) := (G*x+y)*(u+G*v)

theorem mixed (G x x' y y' u u' v v' : ℤ) :
    block G x y u v - block G x' y u' v - block G x y' u v' +
      block G x' y' u' v' =
    G^2*((x-x')*(v-v')) + (u-u')*(y-y') := by
  unfold block
  ring

/-- If the smooth term dominates the small digital term, but their
sum in absolute values stays below 1 minus tolerance, no integer fits. -/
theorem impossible {a b t : ℝ} {m : ℤ}
    (hl : t + |b| < |a|) (hu : |a| + |b| + t < 1)
    (hm : |a+b-(m:ℝ)| ≤ t) : False := by
  have h : |(m:ℝ)| < 1 := by
    calc
      _ = |a+b-(a+b-(m:ℝ))| := by ring_nf
      _ ≤ |a+b| + |a+b-(m:ℝ)| := abs_sub _ _
      _ < 1 := by linarith [abs_add_le a b]
  have hn : -1 < m ∧ m < 1 := by exact_mod_cast abs_lt.mp h
  have : m = 0 := by omega
  subst m
  simp at hm
  have hh : |a| ≤ |a+b| + |b| := by
    calc
      _ = |a+b-b| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

#print axioms shift
#print axioms curvature
#print axioms mixed
#print axioms impossible
end Lumen.Twist
