import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.Prefix

/-- The central level carry, and the one immediately above it.
    B denotes b^k. The offset l can be negative. -/
private theorem step {b B x y l t w : ℤ} (hb : 0 < b) (hB : 0 < B)
    (h : y = x + B*(l + b*(t + b*w))) :
    y/B ≡ x/B+l [ZMOD b] ∧
    y/(B*b) ≡ x/(B*b) + t + ((x/B)%b+l)/b [ZMOD b] := by
  have hd : y/B = x/B+l + b*(t + b*w) := by
    rw [h, Int.add_mul_ediv_left _ _ hB.ne']
    ring
  have he : (x/B+l)/b = ((x/B)%b+l)/b + x/(B*b) := by
    have hr : x/B+l = ((x/B)%b+l) + b*(x/B/b) := by
      linear_combination -(Int.emod_add_mul_ediv (x/B) b)
    rw [hr, Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_ediv_of_nonneg hB.le]
  constructor
  · rw [hd, Int.modEq_iff_dvd]
    exact ⟨-(t+b*w), by ring⟩
  · rw [← Int.ediv_ediv_of_nonneg hB.le, hd, Int.add_mul_ediv_left _ _ hb.ne', he,
        Int.modEq_iff_dvd]
    exact ⟨-w, by ring⟩

/-- Unreduced quotient above the k-th digit after appending d at B = b^k.
    Both hypotheses on the low part and digit place are essential. -/
theorem carries {a b B : ℤ} (hb : 0 < b) (hB : 0 < B) (ha : a ≡ b-1 [ZMOD b^2])
    (hdiv : b^2 ∣ B) (d : ℤ) :
    (a+d*B)^2/B ≡ a^2/B-2*d [ZMOD b] ∧
    (a+d*B)^3/B ≡ a^3/B+3*d [ZMOD b] ∧
    (a+d*B)^2/(B*b) ≡ a^2/(B*b)+2*d+((a^2/B)%b-2*d)/b [ZMOD b] ∧
    (a+d*B)^3/(B*b) ≡ a^3/(B*b)-6*d+((a^3/B)%b+3*d)/b [ZMOD b] := by
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp ha.symm
  obtain ⟨w, hw⟩ := hdiv
  have h : a = b-1+b^2*u := by linear_combination hu
  have s := step (x := a^2) (y := (a+d*B)^2) (l := -(2*d)) (t := 2*d)
    (w := 2*u*d + d^2*w) hb hB (by rw [h, hw]; ring)
  have c := step (x := a^3) (y := (a+d*B)^3) (l := 3*d) (t := -(6*d))
    (w := (3+6*u*(b-1)+3*b^2*u^2)*d + 3*a*d^2*w+d^3*B*w) hb hB
    (by rw [h, hw]; ring)
  simpa only [sub_eq_add_neg] using And.intro s.1 (And.intro c.1 (And.intro s.2 c.2))

/-- The cubic differencing step with index y in the fixed residue class.
    A and C are the two phase coefficients. -/
theorem shift (A C S Q h r y : ℚ) :
    let n := r + Q*y
    let t := h*S*Q
    A*(n+t)^2 + C*(n+t)^3 - (A*n^2 + C*n^3) =
      (3*h*S*Q^3*C)*y^2 + (2*h*S*Q^2*A + 6*C*t*r*Q + 3*C*t^2*Q)*y +
      (2*A*r*t + A*t^2 + 3*C*r^2*t + 3*C*r*t^2 + C*t^3) := by
  dsimp
  ring

#print axioms carries
#print axioms shift
end Lumen.Prefix
