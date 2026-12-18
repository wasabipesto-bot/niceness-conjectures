-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Lumen.Spacing
set_option maxHeartbeats 2000000

theorem pair (m u x y a b : ℤ) (ha : m ∣ a*(u+x)) (hb : m ∣ b*(u+y)) :
    m ∣ a*b*(y-x) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  refine ⟨a*q-b*p, ?_⟩
  linear_combination a*hq-b*hp

theorem triple (m u x y z a b c : ℤ)
    (ha : m ∣ a*(u+x)) (hb : m ∣ b*(u+y)) (hc : m ∣ c*(u+z)) :
    m^2 ∣ a*b*c*(y-x)*(z-y)*(z-x) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  obtain ⟨r,hr⟩ := hc
  refine ⟨a*q*r*(z-y)-b*p*r*(z-x)+c*p*q*(y-x), ?_⟩
  calc
    _ = a*(b*(u+y))*(c*(u+z))*(z-y) - b*(a*(u+x))*(c*(u+z))*(z-x)
        + c*(a*(u+x))*(b*(u+y))*(y-x) := by ring
    _ = _ := by rw [hp,hq,hr]; ring

theorem two_gap (M m u x y a b t s : ℤ)
    (hm : M ≤ m) (hs : 0 < s) (ht : 0 < t)
    (hx : x < y) (ha : 0 < a) (hb : 0 < b)
    (h1 : m ∣ a*(u+x)) (h2 : m ∣ b*(u+y))
    (h3 : a*t^2 < s^2) (h4 : b*t^2 < s^2) :
    M*t^4 < (y-x)*s^4 := by
  have h := le_trans hm (Int.le_of_dvd (by have := sub_pos.mpr hx; positivity)
    (pair m u x y a b h1 h2))
  have h' : (a*t^2)*(b*t^2) < s^2*s^2 :=
    mul_lt_mul_of_pos_right h3 (by positivity : 0 < b*t^2) |>.trans
      (mul_lt_mul_of_pos_left h4 (by positivity))
  calc
    _ ≤ a*b*(y-x)*t^4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (y-x)*((a*t^2)*(b*t^2)) := by ring
    _ < (y-x)*(s^2*s^2) := mul_lt_mul_of_pos_left h' (sub_pos.mpr hx)
    _ = _ := by ring

theorem three_gap (M m u x y z a b c t s : ℤ)
    (hM : 0 < M) (hm : M ≤ m) (hs : 0 < s) (ht : 0 < t)
    (hx : x < y) (hy : y < z) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : m ∣ a*(u+x)) (h2 : m ∣ b*(u+y)) (h3 : m ∣ c*(u+z))
    (h4 : a*t^2 < s^2) (h5 : b*t^2 < s^2) (h6 : c*t^2 < s^2) :
    4*M^2*t^6 < (z-x)^3*s^6 := by
  have hxy := sub_pos.mpr hx
  have hyz := sub_pos.mpr hy
  have hxz := sub_pos.mpr (lt_trans hx hy)
  have h := Int.le_of_dvd (by positivity) (triple m u x y z a b c h1 h2 h3)
  have hm' : M^2 ≤ m^2 := by nlinarith
  have hg : 4*M^2 ≤ a*b*c*(z-x)^3 := by
    have hgap : 4*(y-x)*(z-y) ≤ (z-x)^2 := by nlinarith [sq_nonneg (x+z-2*y)]
    have hh := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ a*b*c*(z-x))
    linarith only [hm',h,hh]
  have h' : (a*t^2)*(b*t^2)*(c*t^2) < s^2*s^2*s^2 := by
    have hab : (a*t^2)*(b*t^2) < s^2*s^2 :=
      (mul_lt_mul_of_pos_right h4 (by positivity : 0 < b*t^2)).trans
        (mul_lt_mul_of_pos_left h5 (by positivity))
    exact (mul_lt_mul_of_pos_right hab (by positivity : 0 < c*t^2)).trans
      (mul_lt_mul_of_pos_left h6 (by positivity))
  calc
    _ ≤ a*b*c*(z-x)^3*t^6 := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (z-x)^3*((a*t^2)*(b*t^2)*(c*t^2)) := by ring
    _ < (z-x)^3*(s^2*s^2*s^2) := mul_lt_mul_of_pos_left h' (by positivity)
    _ = _ := by ring

#print axioms two_gap
#print axioms three_gap
end Lumen.Spacing
