-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.ShortDirection

set_option maxHeartbeats 1500000

/-- At any averaging step B, use m = d * z and the inverse of X/d
modulo z. The resonance denominator Q can differ from B. -/
theorem eliminate (m d z x g R I X' B r l n Q t A : ℤ)
    (hd0 : d ≠ 0) (hm : m = d*z) (hd : x^3 = d*X') (hi : X'*I ≡ 1 [ZMOD z])
    (hr : m ∣ r*B^2*(l+n*R)*x^3)
    (hs : R*x^2 ≡ g [ZMOD m]) (hq : Q*x^3 = g*m*A+g*t) :
    z ∣ r*B^2*g^2*(l^3*t^2+n^3*g*Q^2) := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp hs
  have hu : m ∣ r*B^2*(l*x^3+n*g*x) := by
    obtain ⟨a,ha⟩ := hr
    refine ⟨a+r*B^2*n*x*c,?_⟩
    linear_combination ha + r*B^2*n*x*hc
  have hv : m ∣ r*B^2*x^3*(l^3*x^6+n^3*g^3) := by
    convert dvd_mul_of_dvd_left hu ((l*x^3)^2-l*x^3*(n*g*x)+(n*g*x)^2) using 1
    ring
  have hw : m ∣ x^3*(r*B^2*g^2*(l^3*t^2+n^3*g*Q^2)) := by
    obtain ⟨a,ha⟩ := hv
    refine ⟨a*Q^2-x^3*r*B^2*l^3*g*A*(Q*x^3+g*t),?_⟩
    linear_combination Q^2*ha - x^3*r*B^2*l^3*(Q*x^3+g*t)*hq
  let L := r*B^2*g^2*(l^3*t^2+n^3*g*Q^2)
  have h : z ∣ X'*L := by
    obtain ⟨a,ha⟩ := hw
    refine ⟨a,?_⟩
    apply mul_left_cancel₀ hd0
    unfold L
    rw [← mul_assoc, ← hd, ← mul_assoc d z, ← hm, ha]
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp hi
  change z ∣ L
  refine ⟨a*I+b*L,?_⟩
  linear_combination I*ha + L*hb

/-- Write Y = X/g and t = τ/g (signed). With a primitive
resonance B divides m, and the step Q can be replaced by B in
denominator tests, without changing the actual progression. -/
theorem compress (m Q A Y t u v : ℤ)
    (hq : Q*Y = m*A+t) (hA : Q*u+A*v = 1) :
    let B : ℤ := Int.gcd Q t
    B ∣ m ∧ ∀ F : ℤ, (m ∣ Q^2*F ↔ m ∣ B^2*F) := by
  intro B
  have h : B ∣ Q := Int.gcd_dvd_left Q t
  have h' : B ∣ t := Int.gcd_dvd_right Q t
  constructor
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := h'
    refine ⟨a*(m*u+Y*v)-b*v,?_⟩
    linear_combination -m*hA - v*hq + (m*u+Y*v)*ha - v*hb
  intro F
  constructor
  · rintro ⟨k,hk⟩
    let a := Int.gcdA Q t + Y*Int.gcdB Q t
    let b := -A*Int.gcdB Q t
    have hb : B = Q*a+m*b := by
      unfold B a b
      rw [Int.gcd_eq_gcd_ab]
      linear_combination -(Int.gcdB Q t)*hq
    refine ⟨k*a^2+b*(2*Q*a+m*b)*F,?_⟩
    rw [hb]
    linear_combination a^2*hk
  · rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := h
    refine ⟨k*j^2,?_⟩
    rw [hj]
    linear_combination j^2*hk

/-- Charge mixed modes off a fixed primitive direction. -/
theorem determinant (Z R l n i j r s : ℤ)
    (hr : Z ∣ r*(l+n*R)) (hs : Z ∣ s*(i+j*R)) :
    Z ∣ r*s*(l*j-i*n) := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hs
  refine ⟨a*s*j-b*r*n,?_⟩
  linear_combination s*j*ha-r*n*hb

#print axioms eliminate
#print axioms compress
#print axioms determinant
end Lumen.ShortDirection
