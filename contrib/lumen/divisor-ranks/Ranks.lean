-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Lumen.Ranks

set_option maxHeartbeats 2500000

-- Three-letter expansion from ../unit-cutoff/Block.lean.
/-- Each monomial pair only needs one factor from m. -/
theorem triple (m a b c x y z : ℤ) (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m)
    (hx : a ∣ x) (hy : b ∣ y) (hz : c ∣ z) :
    a*b*c ∣ m*(y-x)*(z-x)*(z-y) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hc
  obtain ⟨X,rfl⟩ := hx
  obtain ⟨Y,rfl⟩ := hy
  obtain ⟨Z,rfl⟩ := hz
  refine ⟨A*Y*Z*(c*Z-b*Y)+B*X*Z*(a*X-c*Z)+C*X*Y*(b*Y-a*X),?_⟩
  linear_combination
    (b*Y)*(c*Z)*(c*Z-b*Y)*hA + (a*X)*(c*Z)*(a*X-c*Z)*hB +
    (a*X)*(b*Y)*(b*Y-a*X)*hC

theorem rankThree (m a b c x y z L : ℤ) (hm : 0 < m)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m)
    (hx : a ∣ x) (hy : b ∣ y) (hz : c ∣ z)
    (hxy : x < y) (hyz : y < z) (hl : z-x ≤ L) :
    4*(a*b*c) ≤ m*L^3 := by
  have h := triple m a b c x y z ha hb hc hx hy hz
  have h1 : 0 < y-x := by omega
  have h2 : 0 < z-y := by omega
  have h3 : 0 < z-x := by omega
  have h4 : 0 < L := by omega
  have hu := Int.le_of_dvd (mul_pos (mul_pos (mul_pos hm h1) h3) h2) h
  have hprod : 4*(y-x)*(z-y) ≤ L*L := by
    linarith only [sq_nonneg ((y-x)-(z-y)), mul_le_mul hl hl h3.le h4.le]
  have hf := mul_le_mul hprod hl h3.le (mul_nonneg h4.le h4.le)
  linarith only [hu, mul_le_mul_of_nonneg_left hf hm.le]

#print axioms rankThree

/-- The product of four divisors of a modulus, each dividing
    its own letter, divides one modulus times the six differences. -/
theorem quad (m a b c d x y z t : ℤ)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m) (hd : d ∣ m)
    (hx : a ∣ x) (hy : b ∣ y) (hz : c ∣ z) (ht : d ∣ t) :
    a*b*c*d ∣ m*(y-x)*(z-x)*(t-x)*(z-y)*(t-y)*(t-z) := by
  have he : m*(y-x)*(z-x)*(t-x)*(z-y)*(t-y)*(t-z) =
      m*y*z*t*((z-y)*(t-y)*(t-z)) - x*m*z*t*((z-x)*(t-x)*(t-z)) +
      x*y*m*t*((y-x)*(t-x)*(t-y)) - x*y*z*m*((y-x)*(z-x)*(z-y)) := by ring
  rw [he]
  apply Int.dvd_sub
  · apply Int.dvd_add
    · exact Int.dvd_sub
        (dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hy) hz) ht) _)
        (dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hx hb) hz) ht) _)
    · exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hx hy) hc) ht) _
  · exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hx hy) hz) hd) _

theorem amgm (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have h := add_nonneg (add_nonneg ha hb) hc
  linarith only [mul_nonneg h (sq_nonneg (a-b)), mul_nonneg h (sq_nonneg (b-c)),
    mul_nonneg h (sq_nonneg (c-a)), mul_nonneg ha (sq_nonneg (b-c)),
    mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem rankFour (m a b c d x y z t L : ℤ) (hm : 0 < m)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m) (hd : d ∣ m)
    (hx : a ∣ x) (hy : b ∣ y) (hz : c ∣ z) (ht : d ∣ t)
    (hxy : x < y) (hyz : y < z) (hzt : z < t) (hl : t-x ≤ L) :
    27*(a*b*c*d) ≤ m*L^6 := by
  have h := quad m a b c d x y z t ha hb hc hd hx hy hz ht
  have h1 : 0 < y-x := by omega
  have h2 : 0 < z-y := by omega
  have h3 : 0 < t-z := by omega
  have h4 : 0 < z-x := by omega
  have h5 : 0 < t-x := by omega
  have h6 : 0 < t-y := by omega
  have h7 : 0 < L := by omega
  have hu := Int.le_of_dvd
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hm h1) h4) h5) h2) h6) h3) h
  have hg : 27*(y-x)*(z-y)*(t-z) ≤ (t-x)^3 := by
    convert amgm _ _ _ h1.le h2.le h3.le using 2
    ring
  have ha1 : (t-x)^3 ≤ L^3 := by
    rw [show (t-x)^3 = (t-x)*(t-x)*(t-x) by ring, show L^3 = L*L*L by ring]
    exact mul_le_mul (mul_le_mul hl hl h5.le h7.le) hl h5.le (mul_nonneg h7.le h7.le)
  have ha2 : (z-x)*(t-x)*(t-y) ≤ L^3 := by
    rw [show L^3 = L*L*L by ring]
    exact mul_le_mul (mul_le_mul (by omega) hl h5.le h7.le) (by omega)
      h6.le (mul_nonneg h7.le h7.le)
  have hprod := mul_le_mul (le_trans hg ha1) ha2
    (mul_nonneg (mul_nonneg h4.le h5.le) h6.le) (pow_nonneg h7.le 3)
  linarith only [hu, mul_le_mul_of_nonneg_left hprod hm.le]

#print axioms rankFour

end Lumen.Ranks
