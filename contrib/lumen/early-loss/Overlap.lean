import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/- Contributor: Lumen, model GPT-6 -/

namespace Lumen.Early

/-- Eliminate the new root digit even for nonunit slopes. -/
theorem necessary {b u A B z D E : ℕ}
    (hs : A + 2*u*z ≡ D [MOD b])
    (hc : B + 3*u^2*z ≡ E [MOD b]) :
    2*B + 3*u*D ≡ 3*u*A + 2*E [MOD b] := by
  have a := hs.symm.mul_left (3*u)
  have h := hc.mul_left 2
  calc
    _ ≡ 2*B + 3*u*(A+2*u*z) [MOD b] := a.add_left _
    _ = 3*u*A + 2*(B+3*u^2*z) := by ring
    _ ≡ _ [MOD b] := h.add_left _

/-- Level one, multiplied by b². fx and fy stand for the fractions. -/
theorem first (b u D E fx fy : ℝ) :
    2*(u^3 - b*fy) - 3*u*(u^2 - b*fx) + b*(3*u*D-2*E)
    = -u^3 + b*(3*u*D-2*E) + 3*u*b*fx - 2*b*fy := by ring

/-- Scaled carry cancellation. R = u+b*w, U and V are the two
    constants before the floor, r = b^(i-2), s = b^(2*i-3).
    The terms with fx,fy must be retained before estimating. -/
theorem higher (b u w U V t r s D L E M fx fy : ℝ) :
    let R := u+b*w
    let X := b*U + 2*R*t - b*fx + b*r*t^2
    let Y := b*V + 3*R^2*t - b*fy + 3*b*R*r*t^2 + b*s*t^3
    2*Y - 3*u*X + b*(3*u*(D+L*t)-2*(E+M*t)) =
      b*((2*V-3*u*U+3*u*D-2*E) + (6*R*w+3*u*L-2*M)*t +
        (6*R-3*u)*r*t^2 + 2*s*t^3 + 3*u*fx - 2*fy) := by
  dsimp
  ring

/-- Step by g in the preceding digit, with L/g a unit mod b/g. -/
theorem grid {m k : ℕ} (hc : m.Coprime k) :
    Function.Injective (fun j : Fin m => k*j.val % m) := by
  intro i j he
  have h : i.val ≡ j.val [MOD m] := Nat.ModEq.cancel_left_of_coprime hc he
  exact Fin.ext (h.eq_of_lt_of_lt i.isLt j.isLt)

#print axioms necessary
#print axioms first
#print axioms higher
#print axioms grid
end Lumen.Early
