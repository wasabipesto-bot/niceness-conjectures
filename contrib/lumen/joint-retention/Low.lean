import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Arithmetic for the low digits, including components at 2 and 3. -/
namespace Lumen.Retention

/-- Valuations up to j-1 leave room for the free digit estimates. -/
theorem third (a j : ℕ) (ha : 0 < a) (hj : j = (a+2)/3) :
    0 < j ∧ j ≤ a ∧ a ≤ 3*j ∧ 3*(j-1) < a ∧ 2*(j-1) ≤ a-j := by omega

def startCost (k t : ℕ) : ℕ := 2*k^2 + k + (2*k+3)*t

theorem start {q b t : ℕ} (f : ℕ → ℕ)
    (init : q*f 1 ≤ b*(3+7*t))
    (step : ∀ k, 1 ≤ k →
      q*f (k+1) ≤ b*(q*f k) + b^(k+1)*(5*(2*k+t)+1))
    (k : ℕ) (hk : 1 ≤ k) :
    q*f k ≤ b^k*(3*startCost k t) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact init.trans (Nat.mul_le_mul_left _ (by unfold startCost; omega))
  | succ k h ih =>
    apply (step k h).trans
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left b ih) _).trans
    rw [← Nat.mul_assoc, ← pow_succ', ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold startCost
    nlinarith

/-- If the second progression has a root, its kernel has size at
    most six. Modulus L may include the ramified primes 2 and 3. -/
theorem kernel {u v L : ℕ} (prim : Nat.gcd L (Nat.gcd u v) = 1)
    (h : Nat.gcd L (3*v) ∣ 2*u) : Nat.gcd L (3*v) ∣ 6 := by
  let g := Nat.gcd L (3*v)
  have h1 : g ∣ 6*u := by
    rw [show 6*u = 3*(2*u) by ring]
    exact dvd_mul_of_dvd_right h _
  have h2 : g ∣ 6*v := by
    rw [show 6*v = 2*(3*v) by ring]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have h3 : g ∣ 6*L := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hh := Nat.dvd_gcd h3 (Nat.dvd_gcd h1 h2)
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, prim, Nat.mul_one] at hh
  exact hh

/-- With 2^s ≤ b, the divisor bound (7*s*m)^9 ≤ b^(m/16)
    follows by taking binary logarithms and rounding upwards. -/
theorem tv_slack (s m : ℕ) (hs : 120000 ≤ s) (hm : 192 ≤ m) :
    16*(9*(3+s+m)) ≤ s*m := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hm
  nlinarith

/-- 16^i * 128 is absorbed while saving b^(-4) at one step.
    2^(4i+7) ≤ b^(m/1000), (m-1)/40 ≥ 4+m/1000. -/
theorem transfer_slack (s i m : ℕ) (hs : 120000 ≤ s)
    (hm : 192 ≤ m) (hi : i/6 = m) :
    1000*(4*i+7) ≤ s*m ∧ 40*(4000+m) ≤ 1000*(m-1) ∧ 32*(4000+m) ≤ 1000*m := by
  have h := Nat.mul_le_mul_right m hs
  omega

end Lumen.Retention
