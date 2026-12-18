-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.TwoLifts

set_option maxHeartbeats 1500000

/-- The sum of the lift frequency and the cell frequency divided by
m.  Clear the denominators, with k/g = v and r/g = d. -/
theorem linear (k l n m r R u g v d s P : ℤ)
    (h : r*(l+n*R) = m*u) (hk : k = g*v)
    (hr : r = g*d) (hp : P = d*s+v*u) :
    d*(s*m+k*(l+n*R)) = P*m := by
  rw [hk, hp]
  rw [hr] at h
  linear_combination v*h

/-- The lifted phase yX mod m, where y can include the factor 2
from the quadratic spectrum. -/
theorem eliminate (m r l n x y t : ℤ)
    (h : m ∣ r*(l*x^2+n)) (ht : y*x^3 ≡ t [ZMOD m]) :
    m ∣ r*(l^3*t^2+n^3*y^2) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp ht
  let c := (l*x^2)^2-n*l*x^2+n^2
  refine ⟨a*c*y^2+b*r*l^3*(t+y*x^3),?_⟩
  unfold c
  linear_combination ((l*x^2)^2-n*l*x^2+n^2)*y^2*ha + r*l^3*(t+y*x^3)*hb

/-- Given a common multiple H of the two multipliers, use the
inverse of x squared to obtain the reduced digit denominator test. -/
theorem recover (m r y H x Z R : ℤ)
    (hi : R*x^2 ≡ 1 [ZMOD m]) (hr : r ∣ H) (hy : y ∣ H)
    (hs : m ∣ r*(x^2-Z^2)) (hc : m ∣ y*(x^3-Z^3)) :
    m ∣ H*(x-Z) := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hc
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp hi
  obtain ⟨s,hs⟩ := hr
  obtain ⟨t,ht⟩ := hy
  refine ⟨R*(b*t-a*s*Z)+c*H*(x-Z),?_⟩
  linear_combination -R*s*Z*ha + R*t*hb + H*(x-Z)*hc -
    R*Z*(x^2-Z^2)*hs + R*(x^3-Z^3)*ht

#print axioms linear
#print axioms eliminate
#print axioms recover
end Lumen.TwoLifts
