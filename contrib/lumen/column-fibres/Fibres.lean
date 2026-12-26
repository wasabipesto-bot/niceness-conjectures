import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Arithmetic in the combined phase and the simultaneous cube fibres. -/
namespace Lumen.Column
open Finset

def weight (b p : ℕ) := b / p ^ b.factorization p

/-- For each p dividing q = bB/G choose a column with 3δ = G * a p.
The sum recovers G even when no single pair has capped gcd G. -/
theorem selector {b q G : ℕ} (hb : b ≠ 0) (hq : q ≠ 0)
    (supp : ∀ p ∈ q.primeFactors, p ∣ b) (a : ℕ → ℕ)
    (ha : ∀ p ∈ q.primeFactors, ¬p ∣ a p) :
    (∑ p ∈ q.primeFactors, weight b p) ≤ b^2 ∧
    Nat.gcd (G*q) (∑ p ∈ q.primeFactors, weight b p * (G * a p)) = G := by
  constructor
  · have hc : q.primeFactors.card ≤ b := by
      rw [← card_range b] -- only the upper bound
      apply card_le_card_of_injOn (fun p => p-1)
      · intro p hp
        have hp' := (Nat.mem_primeFactors.mp hp).1.pos
        have hpb := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (supp p hp)
        exact mem_range.mpr (by dsimp; omega)
      · intro p hp r hr he
        have hp' := (Nat.mem_primeFactors.mp hp).1.pos
        have hr' := (Nat.mem_primeFactors.mp hr).1.pos
        dsimp at he
        omega
    calc
      _ ≤ ∑ _p ∈ q.primeFactors, b := sum_le_sum fun p _ => Nat.ordCompl_le b p
      _ = q.primeFactors.card * b := by simp
      _ ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hc
  · let f := fun p => weight b p * a p
    have hc : q.Coprime (∑ p ∈ q.primeFactors, f p) := by
      apply Nat.coprime_of_dvd
      intro p hp hpq
      have hm := hp.mem_primeFactors hpq hq
      have hd : p ∣ ∑ r ∈ q.primeFactors.erase p, f r := by
        apply Finset.dvd_sum
        intro r hr
        obtain ⟨hne, hrq⟩ := mem_erase.mp hr
        have hrp := (Nat.mem_primeFactors.mp hrq).1
        have hd := supp p hm
        rw [← Nat.ordProj_mul_ordCompl_eq_self b r] at hd
        exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp hd).resolve_left
          fun h => hne (Nat.prime_eq_prime_of_dvd_pow hp hrp h).symm) _
      rw [← sum_erase_add _ f hm, Nat.dvd_add_right hd]
      exact fun h => ha p hm ((hp.dvd_mul.mp h).resolve_left (Nat.not_dvd_ordCompl hp hb))
    have hs : (∑ p ∈ q.primeFactors, weight b p * (G * a p)) =
        G * ∑ p ∈ q.primeFactors, f p := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [hs, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

/-- A unit cube fibre has at most one lift in a given residue modulo p
up to losing a single factor 3 at the ramified prime. -/
theorem lift {p x h k : ℕ} (hp : p.Prime) (hx : ¬p ∣ x) (hh : p ∣ h)
    (hc : x^3 ≡ (x+h)^3 [MOD p^k]) : p^k ∣ 3*h := by
  have he : (x+h)^3 = x^3 + h * (3*x^2 + 3*x*h + h^2) := by ring
  rw [he] at hc
  have hd := (Nat.modEq_iff_dvd' (by omega)).mp hc
  rw [Nat.add_sub_cancel_left] at hd
  have hu := (hp.coprime_iff_not_dvd.mpr hx).pow_right 2
  by_cases h3 : p ∣ 3
  · have : p = 3 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_three (m := 1) (by simpa)
    subst p
    obtain ⟨v, rfl⟩ := hh
    have hf : 3*(3*v) * (x^2 + 3*x*v + 3*v^2) =
        3*v * (3*x^2 + 3*x*(3*v) + (3*v)^2) := by ring
    rw [← hf] at hd
    have hn : ¬3 ∣ x^2 + 3*x*v + 3*v^2 := by
      rw [Nat.dvd_add_left (dvd_mul_right 3 _),
        Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right 3 x) v)]
      exact hp.coprime_iff_not_dvd.mp hu
    exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right hd
  · have hn : ¬p ∣ 3*x^2 + 3*x*h + h^2 := by
      rw [Nat.dvd_add_left (dvd_pow hh (by decide : 2 ≠ 0)),
        Nat.dvd_add_left (dvd_mul_of_dvd_right hh (3*x))]
      exact fun h' => hp.coprime_iff_not_dvd.mp hu ((hp.dvd_mul.mp h').resolve_left h3)
    exact dvd_mul_of_dvd_right
      (((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right hd) _

#print axioms selector
#print axioms lift

/-- Inverse estimate. u = sqrt(q), r = sqrt(bB), M is the column modulus. -/
theorem inverse {m F r M u : ℝ} (hm : 0 ≤ m) (hF : 1 ≤ F)
    (hr : 0 < r) (hM : 1 ≤ M) (hu : 0 < u)
    (hphase : m*u ≤ 20*F*r^2 + 24*r*u) (hg : r^2 ≤ 3*M*u^2) :
    m^2 ≤ 4096*F^2*r^2*M := by
  have hf : 0 < F := by linarith
  rcases le_total m (64*r) with h|h
  · have h1 := pow_le_pow_left₀ hm h 2
    have h2 := mul_le_mul_of_nonneg_right
      (show 1 ≤ F^2*M from one_le_mul_of_one_le_of_one_le (one_le_pow₀ hF) hM)
      (sq_nonneg r)
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right h hu.le
    have h2 : m*u ≤ 32*F*r^2 := by linarith
    have h3 := pow_le_pow_left₀ (mul_nonneg hm hu.le) h2 2
    have h4 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 4096*F^2*r^2 by positivity)
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hu)).mp
    linarith only [h3, h4, show 0 ≤ F^2*r^4 by positivity]

/-- T is the denominator common to the two offsets. t³ = b.
These hypotheses are the large-m bounds on q, the step numerator a,
and the order D of the linear phase. -/
theorem resolution {T q a D t B : ℝ} (ht : 1 ≤ t) (hB : t^24 ≤ B)
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ D)
    (hu : 2*q ≤ t^4) (hn : a*t^3 ≤ 3*q)
    (hl : 8*D ≤ t^2) (hc : T ≤ 6*q*a*D) :
    t^3*T^3 ≤ B := by
  have ht' : 0 < t := by linarith
  have ha' : 2*a ≤ 3*t := by
    apply (mul_le_mul_iff_left₀ (show 0 < t^3 by positivity)).mp
    linarith
  have h1 := mul_le_mul hu ha' (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hl (by positivity) (by positivity)
  have h3 : T ≤ t^7 := by linarith [show 0 ≤ t^7 by positivity]
  calc
    _ ≤ t^3*(t^7)^3 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT h3 3) (by positivity)
    _ = t^24 := by ring
    _ ≤ B := hB

/-- Linear rotation on a single prefix progression. Clearing the denominator
of the count m/q ≤ 3(1+bB/(qD)) gives the last hypothesis. -/
theorem rotation {m q D t B : ℝ} (ht : 0 < t) (hB : 0 < B) (hd : 0 ≤ D)
    (hm : 48*t*B ≤ m) (h : 6*q ≤ m)
    (hrot : m*D ≤ 3*(q*D+t^3*B)) : 8*D ≤ t^2 := by
  apply (mul_le_mul_iff_left₀ (show 0 < t*B by positivity)).mp
  linarith only [mul_le_mul_of_nonneg_right hm hd, mul_le_mul_of_nonneg_right h hd, hrot]

#print axioms inverse
#print axioms resolution
#print axioms rotation
end Lumen.Column
