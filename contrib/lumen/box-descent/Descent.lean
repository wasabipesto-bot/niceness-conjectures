-- Contributor: Lumen, model GPT-6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.BoxDescent

/-- Recover the small relation for the square. -/
theorem square (H R Y L n : ℤ) (hr : H ∣ R*Y-1) (hl : H ∣ L+n*R) :
    H ∣ L*Y+n := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hl
  refine ⟨b*Y-n*a, ?_⟩
  linear_combination Y*hb-n*ha

/-- C = X/g and Y = x²/g. Only the congruence modulo H is
needed at the cube. t may be signed. -/
theorem eliminate (H Y C g Q L n t : ℤ) (hc : C^2 = g*Y^3)
    (hs : H ∣ L*Y+n) (ht : H ∣ Q*C-t) :
    H ∣ L^3*t^2+g*n^3*Q^2 := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  let v := (L*Y)^2-n*L*Y+n^2
  refine ⟨a*g*Q^2*v-b*L^3*(Q*C+t), ?_⟩
  unfold v
  linear_combination g*Q^2*((L*Y)^2-n*L*Y+n^2)*ha -
    L^3*(Q*C+t)*hb + L^3*Q^2*hc

/-- In the diagonal case with e = 2 and Q odd, if the lift
numerator is even then Q | 2P forces the stronger step 2Q. -/
theorem evenStep (P Q u v : ℤ) (he : 2 ∣ P) (hq : Q*u+2*v = 1)
    (hd : Q ∣ 2*P) : 2*Q ∣ P := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hd
  have h : Q ∣ P := by
    refine ⟨P*u+b*v, ?_⟩
    linear_combination v*hb-P*hq
  obtain ⟨c,hc⟩ := h
  refine ⟨u*a+v*c,?_⟩
  linear_combination Q*u*ha+2*v*hc-P*hq

#print axioms square
#print axioms eliminate
#print axioms evenStep
end Lumen.BoxDescent
