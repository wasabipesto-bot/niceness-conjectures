-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Lumen.SmoothBridge

def unit6 (q : ℤ) : Prop := ¬ 2 ∣ q ∧ ¬ 3 ∣ q

lemma neighbour {k q A : ℤ} (h : k ∣ 1+q*A) (hb : 2 ∣ k ∨ 3 ∣ k) :
    unit6 q ∨ unit6 (q+k) := by
  have cop : ∀ p : ℤ, (p = 2 ∨ p = 3) → p ∣ k → ¬ p ∣ q := by
    intro p hp hpk hpq
    have h1 := dvd_trans hpk h
    have h2 := dvd_mul_of_dvd_left hpq A
    rcases hp with rfl | rfl <;> omega
  have h2 := cop 2 (.inl rfl)
  have h3 := cop 3 (.inr rfl)
  unfold unit6
  omega

/-- If a reduced approximation has bad denominator, a large enough
positive error produces a nearby relation with denominator prime to six.
For negative error apply this to -z and -A. -/
theorem adjust {m z A k Q t : ℤ} (hk : 0 < k) (ht : 0 < t)
    (he : k*z = m*A+t) (ha : A.gcd k = 1) (hb : 2 ∣ k ∨ 3 ∣ k)
    (hl : k*t < m) (hu : m ≤ (Q-k)*t) :
    ∃ q H : ℤ, 0 < q ∧ q ≤ Q ∧ unit6 q ∧
      -t ≤ q*z-m*H ∧ q*z-m*H ≤ t := by
  let a := -A.gcdA k
  let j := (m-a*t)/(k*t)
  let q := a+j*k
  have hj : 0 ≤ m-q*t ∧ m-q*t < k*t := by
    have hp := mul_pos hk ht
    have hz : m-q*t = (m-a*t)%(k*t) := by
      unfold q j
      linarith only [Int.ediv_mul_add_emod (m-a*t) (k*t)]
    rw [hz]
    exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have hd : k ∣ 1+q*A := by
    refine ⟨A.gcdB k+j*A, ?_⟩
    have hy := Int.gcd_eq_gcd_ab A k
    rw [ha] at hy
    unfold q a
    push_cast at hy
    linarith only [hy]
  obtain ⟨u,hc,hv⟩ : ∃ u : ℤ, (u=q ∨ u=q+k) ∧ unit6 u := by
    rcases neighbour hd hb with h | h
    · exact ⟨q,Or.inl rfl,h⟩
    · exact ⟨q+k,Or.inr rfl,h⟩
  have hdu : k ∣ 1+u*A := by
    rcases hc with rfl | rfl
    · exact hd
    · rw [show 1+(q+k)*A = 1+q*A+k*A by ring]
      obtain ⟨w, hw⟩ := hd
      exact ⟨w+A, by rw [hw, mul_add]⟩
  obtain ⟨H,hH⟩ := hdu
  have hz : k*(u*z-m*H) = u*t-m := by
    linear_combination u*he + m*hH
  refine ⟨u,H,?_,?_,hv,?_,?_⟩
  · apply (Int.mul_lt_mul_left ht).mp
    rcases hc with h | h <;> rw [h] <;> linarith
  · apply (Int.mul_le_mul_left ht).mp
    rcases hc with h | h <;> rw [h] <;> linarith [mul_pos hk ht]
  · apply (Int.mul_le_mul_left hk).mp
    rw [hz]
    rcases hc with h | h <;> rw [h] <;> linarith [mul_pos hk ht]
  · apply (Int.mul_le_mul_left hk).mp
    rw [hz]
    rcases hc with h | h <;> rw [h] <;> linarith [mul_pos hk ht]

#print axioms adjust
end Lumen.SmoothBridge
