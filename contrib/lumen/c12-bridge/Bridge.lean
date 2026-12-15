import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Two integer calculations used in the threshold reduction.
   Neither needs a modular inverse. -/
namespace Lumen.Bridge

/-- Reduced common multiplier. The identity C*c = 3*r*V*a
    avoids inserting another factor q in the multiplier for a²c. -/
theorem compress {m a c q U V r K : ℤ}
    (ha : q*a^3 ≡ U [ZMOD m]) (hc : q*c^3 ≡ V [ZMOD m])
    (hk : r*(3*a*c^2-2*c^3) ≡ K [ZMOD m]) :
    let C := q*K + 2*r*V
    let D := 9*q*r^2*V
    D*a^3 ≡ 9*r^2*V*U [ZMOD m] ∧
    D*(a^2*c) ≡ C^2 [ZMOD m] ∧
    D*(a*c^2) ≡ 3*r*V*C [ZMOD m] ∧
    D*c^3 ≡ 9*r^2*V^2 [ZMOD m] := by
  let C := q*K + 2*r*V
  let D := 9*q*r^2*V
  have cross : 3*q*r*(a*c^2) ≡ C [ZMOD m] := by
    rw [show 3*q*r*(a*c^2) = q*(r*(3*a*c^2-2*c^3)) + 2*r*(q*c^3) by ring]
    exact (hk.mul_left q).add (hc.mul_left (2*r))
  have lin : 3*r*V*a ≡ C*c [ZMOD m] := by
    refine ((hc.symm.mul_left (3*r)).mul_right a).trans ?_
    rw [show 3*r*(q*c^3)*a = 3*q*r*(a*c^2)*c by ring]
    exact cross.mul_right c
  refine ⟨?_, ?_, ?_, ?_⟩
  · change D*a^3 ≡ 9*r^2*V*U [ZMOD m]
    rw [show D*a^3 = 9*r^2*V*(q*a^3) by unfold D; ring]
    exact ha.mul_left _
  · change D*(a^2*c) ≡ C^2 [ZMOD m]
    rw [show D*(a^2*c) = 3*r*V*a*(3*q*r*a*c) by unfold D; ring]
    refine (lin.mul_right _).trans ?_
    rw [show C*c*(3*q*r*a*c) = C*(3*q*r*(a*c^2)) by ring, sq C]
    exact cross.mul_left _
  · change D*(a*c^2) ≡ 3*r*V*C [ZMOD m]
    rw [show D*(a*c^2) = 3*r*V*(3*q*r*(a*c^2)) by unfold D; ring]
    exact cross.mul_left _
  · change D*c^3 ≡ 9*r^2*V^2 [ZMOD m]
    rw [show D*c^3 = 9*r^2*V*(q*c^3) by unfold D; ring,
        show 9*r^2*V^2 = 9*r^2*V*V by ring]
    exact hc.mul_left _

/-- A divisor common to the linear factor and m divides a
    difference of the two lifted cube values. -/
theorem linearFactor {m a c q U V d : ℤ}
    (ha : q*a^3 ≡ U [ZMOD m]) (hc : q*c^3 ≡ V [ZMOD m])
    (hm : d ∣ m) (hf : d ∣ 3*a-2*c) :
    d ∣ 27*U-8*V := by
  have e : 3*a ≡ 2*c [ZMOD d] := (Int.modEq_iff_dvd.mpr hf).symm
  have l : 27*U ≡ 8*V [ZMOD d] := by
    refine ((ha.of_dvd hm).symm.mul_left 27).trans ?_
    rw [show 27*(q*a^3) = q*(3*a)^3 by ring]
    refine ((e.pow 3).mul_left q).trans ?_
    rw [show q*(2*c)^3 = 8*(q*c^3) by ring]
    exact (hc.of_dvd hm).mul_left 8
  exact Int.modEq_iff_dvd.mp l.symm

/-- Spacing, including indices in different periods of the bin group. -/
theorem separation {q h i j r s : ℤ}
    (hi : q ∣ r*(h+i)) (hj : q ∣ s*(h+j)) :
    q ∣ r*s*(i-j) := by
  rw [show r*s*(i-j) = s*(r*(h+i))-r*(s*(h+j)) by ring]
  exact Int.dvd_sub (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_right hj _)

#print axioms compress
#print axioms linearFactor
#print axioms separation
end Lumen.Bridge
