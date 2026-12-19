-- Contributor: Lumen, model GPT-6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.Progression

/-- The progression denominator can use g*q*t rather than
d*gcd(q,m)^2 whenever that is better. Here t is signed. -/
theorem step (H m q g X A t : ℤ)
    (hm : H ∣ m) (hx : H ∣ q^2*X) (ht : q*X = g*(m*A+t)) :
    H ∣ g*q*t := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hx
  refine ⟨b-a*g*q*A, ?_⟩
  linear_combination hb - q*ht - g*q*A*ha

/-- In the surviving diagonal, x and the signed offset agree
mod H since both Y and R are 1 there. -/
theorem recover (H m q x Y s A u : ℤ)
    (hm : q*H ∣ m) (hq : q*u = m*A+q*s) (hu : u = Y*x)
    (hy : H ∣ Y-1) (hn : q ≠ 0) : H ∣ x-s := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*A-b*x, mul_left_cancel₀ hn ?_⟩
  linear_combination hq + A*ha - q*hu - q*x*hb

/-- The limiting data of the substitution x = s+a*N. -/
theorem expansion (s a N c p E : ℤ)
    (hc : c = 2*s*a+a^2*N) (hp : p = 3*s*a^2+a^3*N)
    (he : E = 3*s^2*a+N*p) :
    (s+a*N)^2 = s^2+c*N ∧ (s+a*N)^3 = s^3+E*N := by
  constructor
  · linear_combination -N*hc
  · linear_combination -N*he - N^2*hp

/-- The inverse gives a single adjustment B to the address.
4R = 4+BN, Y = x²/4 and 4(YR−1) = m*b. -/
theorem adjust (R Y h N B c b : ℤ)
    (hr : 4*R = 4+B*N) (hy : 4*Y = 4+c*N)
    (hb : 4*(Y*R-1) = h*N*b) (hn : N ≠ 0) :
    h ∣ B*Y+c := by
  refine ⟨b, mul_left_cancel₀ hn ?_⟩
  linear_combination hb - Y*hr - hy

#print axioms step
#print axioms recover
#print axioms expansion
#print axioms adjust
end Lumen.Progression
