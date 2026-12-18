-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Lumen.UnitCutoff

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

/-- No three large divisors within a block, including negative indices.
    The cutoff is written in cubed form to avoid fractional powers. -/
theorem block (m L a b c t i j k : ℤ) (hm : 0 < m)
    (hij : i < j) (hjk : j < k) (hl : k-i ≤ L)
    (ha : a ∣ m) (hb : b ∣ m) (hc : c ∣ m)
    (hx : a ∣ t+i) (hy : b ∣ t+j) (hz : c ∣ t+k)
    (h₁ : m*L^3 < a^3) (h₂ : m*L^3 < b^3) (h₃ : m*L^3 < c^3) : False := by
  have hd := triple m a b c _ _ _ ha hb hc hx hy hz
  rw [show t+j-(t+i) = j-i by ring, show t+k-(t+i) = k-i by ring,
      show t+k-(t+j) = k-j by ring] at hd
  have hp : 0 < m*(j-i)*(k-i)*(k-j) :=
    mul_pos (mul_pos (mul_pos hm (by omega)) (by omega)) (by omega)
  have hu : a*b*c ≤ m*L^3 := by
    apply le_trans (Int.le_of_dvd hp hd)
    rw [show m*L^3 = m*L*L*L by ring]
    have u1 := Int.mul_le_mul_of_nonneg_left (show j-i ≤ L by omega) hm.le
    have u2 := Int.mul_le_mul_of_nonneg_right u1 (show 0 ≤ k-i by omega)
    have u3 := Int.mul_le_mul_of_nonneg_left hl
      (mul_nonneg hm.le (show 0 ≤ L by omega))
    exact le_trans (Int.mul_le_mul_of_nonneg_right (le_trans u2 u3) (by omega))
      (Int.mul_le_mul_of_nonneg_left (by omega)
        (mul_nonneg (mul_nonneg hm.le (by omega)) (by omega)))
  let r := min a (min b c)
  have hlo : m*L^3 < r^3 := by
    rcases min_choice a (min b c) with h|h
    · unfold r; rw [h]; exact h₁
    · unfold r; rw [h]
      rcases min_choice b c with h'|h'
      · rw [h']; exact h₂
      · rw [h']; exact h₃
  have hr : 0 ≤ r := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h.le
    rw [← pow_succ] at hn
    change r^3 ≤ 0 at hn
    have := mul_nonneg hm.le (pow_nonneg (show 0 ≤ L by omega) 3)
    omega
  have hmin : r^3 ≤ a*b*c := by
    have h₄ : r ≤ a := min_le_left _ _
    have h₅ : r ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
    have h₆ : r ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [show r^3 = r*r*r by ring]
    exact mul_le_mul (mul_le_mul h₄ h₅ hr (by omega)) h₆ hr
      (mul_nonneg (by omega) (by omega))
  exact (not_lt_of_ge (le_trans hmin hu)) hlo

/-- Denominators on and off the diagonal, after cancelling the unit X. -/
theorem diagonal (m q r s R l n : ℤ) (hu : m ∣ r*q^2*(1-R))
    (hv : m ∣ s*q^2*(l+n*R)) : m ∣ r*s*q^2*(l+n) := by
  rw [show r*s*q^2*(l+n) = s*n*(r*q^2*(1-R))+r*(s*q^2*(l+n*R)) by ring]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_right hu) (Int.dvd_mul_of_dvd_right hv)

#print axioms block
#print axioms diagonal
end Lumen.UnitCutoff
