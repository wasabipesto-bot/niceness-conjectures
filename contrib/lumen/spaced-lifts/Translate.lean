-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.Spaced

set_option maxHeartbeats 1500000

/-- One offset for all terms in an arbitrary finite row.
The three-way Bezout witness allows primes of r to divide c. -/
theorem inverse (r c a p q w : ℤ) (h : p*r+q*c+w*a = 1)
    (row : List ℤ) :
    ∃ z : ℤ, ∀ i ∈ row, (Int.gcd r (a+c*i) : ℤ) ∣ z*c-1 := by
  induction row with
  | nil => exact ⟨0, by simp⟩
  | cons i rest ih =>
    obtain ⟨z,hz⟩ := ih
    let y := q-w*i
    refine ⟨z+y-z*y*c,?_⟩
    have he : (z+y-z*y*c)*c-1 = -(y*c-1)*(z*c-1) := by ring
    intro j hj
    rw [he]
    rcases List.mem_cons.mp hj with hji|hjr
    · subst j
      apply dvd_mul_of_dvd_left
      obtain ⟨s,hs⟩ := Int.gcd_dvd_left r (a+c*i)
      obtain ⟨t,ht⟩ := Int.gcd_dvd_right r (a+c*i)
      refine ⟨p*s+w*t,?_⟩
      unfold y
      linear_combination -h + p*hs + w*ht
    · exact dvd_mul_of_dvd_right (hz j hjr) _

theorem translate (r c a p q w : ℤ) (h : p*r+q*c+w*a = 1)
    (row : List ℤ) :
    ∃ b : ℤ, ∀ i ∈ row, (Int.gcd r (a+c*i) : ℤ) ∣ i-b := by
  obtain ⟨z,hz⟩ := inverse r c a p q w h row
  refine ⟨-z*a,?_⟩
  intro i hi
  obtain ⟨t,ht⟩ := hz i hi
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right r (a+c*i)
  refine ⟨z*s-i*t,?_⟩
  linear_combination z*hs - i*ht

theorem parity (m x A j k : ℤ) (hm : m = 4*j) (hx : x = 2*k) :
    2*x^3 ≠ 4*m*A + 8 ∧ 2*x^3 ≠ 4*m*A - 8 := by
  rw [hm,hx]
  constructor
  · intro h
    have hv : 16*(k^3-j*A) = 8 := by linear_combination h
    omega
  · intro h
    have hv : 16*(k^3-j*A) = -8 := by linear_combination h
    omega

#print axioms translate
#print axioms parity
end Lumen.Spaced
