import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6. Ingredients for issue 183. -/
namespace Lumen.Dual

/-- The exact stationary change of variable, with the common denominator
cleared. The translated cubic has linear coefficient -3 v y². -/
theorem stationary (v y h : ℝ) :
    v*(y+h)^3 - 3*v*y^2*(y+h) = -2*v*y^3 + v*h^2*(3*y+h) := by ring

/-- Cancellation of symmetric tails at integer endpoints. -/
theorem tails {x j : ℝ} (hp : x+j ≠ 0) (hm : x-j ≠ 0) :
    1/(x+j) + 1/(x-j) = 2*x/((x+j)*(x-j)) := by
  field_simp
  ring

/-- Four consecutive derivatives of the dual phase, writing
c = -2 N/(3 √(3 v)). All statements hold on x > β. -/
theorem chain (c β t a x : ℝ) (hx : β < x) :
    HasDerivAt (fun y => c*((y-β)*Real.sqrt (y-β)) + t*y + a)
      (3*c/2*Real.sqrt (x-β) + t) x ∧
    HasDerivAt (fun y => 3*c/2*Real.sqrt (y-β) + t)
      (3*c/4*(Real.sqrt (x-β))⁻¹) x ∧
    HasDerivAt (fun y => 3*c/4*(Real.sqrt (y-β))⁻¹)
      (-3*c/8*((Real.sqrt (x-β))^3)⁻¹) x ∧
    HasDerivAt (fun y => -3*c/8*((Real.sqrt (y-β))^3)⁻¹)
      (9*c/16*((Real.sqrt (x-β))^5)⁻¹) x := by
  have h : 0 < x-β := sub_pos.mpr hx
  have hn : Real.sqrt (x-β) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hi := hasDerivAt_id' x
  have hd : HasDerivAt (fun y => y-β) 1 x := hi.sub_const β
  have hs := hd.sqrt h.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply HasDerivAt.congr_deriv
      ((((hd.mul hs).const_mul c).add (hi.const_mul t)).add_const a)
    field_simp
    nlinarith [congrArg (fun z : ℝ => c*z) (Real.sq_sqrt h.le)]
  · apply HasDerivAt.congr_deriv ((hs.const_mul (3*c/2)).add_const t)
    field_simp
    ring
  · apply HasDerivAt.congr_deriv ((hs.inv hn).const_mul (3*c/4))
    field_simp
    ring
  · apply HasDerivAt.congr_deriv (((hs.pow 3).inv (pow_ne_zero 3 hn)).const_mul (-3*c/8))
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring

/-- Exponents in §4 for v = N^x. Each term in the normalized
fourth power is bounded by the power with exponent 2λ/7. -/
theorem shifts {x : ℝ} (hl : 1/3 ≤ x) (hu : x ≤ 2/3) :
    let l := 1 - 3*x
    let i := -l/7
    let j := -2*l/7
    0 ≤ i ∧ i ≤ j ∧ j ≤ x ∧
    -2*i = 2*l/7 ∧ -j = 2*l/7 ∧
    (l+i+j)/2 = 2*l/7 ∧ -x - (l+i+j)/2 ≤ 2*l/7 ∧
    (x-1)/2 + l/14 = -3/7 + 2*x/7 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The total-variation budget for the high-frequency term. -/
theorem cutoff (a : ℝ) :
    a + 2 * (-3/7 + 2*a/7) < 0 ↔ a < 6/11 := by
  constructor <;> intro <;> linarith

#print axioms stationary
#print axioms tails
#print axioms chain
#print axioms shifts
#print axioms cutoff
end Lumen.Dual
