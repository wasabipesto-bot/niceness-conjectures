import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6. Ingredients for issue 181. -/
namespace Lumen.Match
open Finset

/-- If a digit has not changed, the added digit is 0 or b-1. -/
theorem matchDigit {b x y c k : ℕ} (hb : 2 ≤ b) (hy : y < b) (hc : c ≤ 1)
    (hk : k ≤ 1) (he : x + y + c = x + b*k) : y = 0 ∨ y = b-1 := by
  rcases (show k = 0 ∨ k = 1 by omega) with h | h <;> simp [h] at he <;> omega

/-- Exact inverse-branch identity before taking the positive square root. -/
theorem centered (n s : ℝ) :
    (n+s)^3 - n^3 = 3*s*((n+s/2)^2 + s^2/12) := by ring

/-- Expand both translates with one common slope. -/
theorem translate (n s d r : ℝ) :
    (n+s+d*r)^3 - (n+s)^3 - 3*d*n^2*r =
      3*d*r*(2*n*s+s^2) + 3*(n+s)*(d*r)^2 + (d*r)^3 := by ring

/-- The first difference divided by u gives the slope up to the indicated error. -/
theorem slope (n d u : ℝ) :
    (n+d*u)^3 - n^3 = u*(3*d*n^2 + 3*d^2*u*n + d^3*u^2) := by ring

private theorem countMultiples (H e : ℕ) (he : 0 < e) :
    ((Icc 1 H).filter (fun h => e ∣ h)).card * e ≤ H := by
  have sub : ((Icc 1 H).filter (fun h => e ∣ h)) ⊆
      (Icc 1 (H/e)).image (fun k => k*e) := by
    intro h hh
    obtain ⟨hh,hd⟩ := mem_filter.mp hh
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
    have eq := Nat.div_mul_cancel hd
    refine mem_image.mpr ⟨h/e, mem_Icc.mpr ⟨?_, Nat.div_le_div_right h₂⟩, eq⟩
    exact Nat.div_pos (Nat.le_of_dvd h₁ hd) he
  have hc := le_trans (card_le_card sub) card_image_le
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.le_div_iff_mul_le he).mp hc

/-- The averaged gcd bound for a common nonzero frequency. The shift h
runs through 1,...,H even when only a subset of shifts survived. -/
theorem averaged (D H m : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∑ h ∈ Icc 1 H, Nat.gcd (D*h) m ≤ D * (m.divisors.card * H) := by
  have one (h : ℕ) :
      Nat.gcd (D*h) m ≤ D * ∑ e ∈ m.divisors, if e ∣ h then e else 0 := by
    have hmem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h m, hm.ne'⟩
    have hw := single_le_sum (f := fun e => if e ∣ h then e else 0)
      (fun e _ => Nat.zero_le _) hmem
    simp only [Nat.gcd_dvd_left, ↓reduceIte] at hw
    have hd : Nat.gcd (D*h) m ∣ D * Nat.gcd h m := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
    exact le_trans (Nat.le_of_dvd (Nat.mul_pos hD (Nat.gcd_pos_of_pos_right h hm)) hd)
      (Nat.mul_le_mul_left D hw)
  refine le_trans (sum_le_sum (fun h _ => one h)) ?_
  rw [← mul_sum, sum_comm]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _e ∈ m.divisors, H := by
      apply sum_le_sum
      intro e he
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact countMultiples H e (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hm)
    _ = _ := by simp

#print axioms matchDigit
#print axioms centered
#print axioms translate
#print axioms slope
#print axioms averaged
end Lumen.Match
