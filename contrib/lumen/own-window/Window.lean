import Pinned
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   The window index, the off-diagonal coefficient, and the leakage estimate. -/
namespace Lumen.Window
open Niceness Finset

theorem digit {p Q s j b : ℕ} (hp : 0 < p) (hQ : 0 < Q) (hb : b = p*Q)
    (hs : b = 10*s) (hj : j < s) (η : ℕ) :
    dig b ((Q^s*η)^3) (rootLen b + (s-1-j)) =
      b^(j+1)*η^3 / p^(3*s) % b := by
  have hr : rootLen b = 2*s := by unfold rootLen; omega
  let i := 2*s+(s-1-j)
  have hi : i+(j+1) = 3*s := by omega
  have hb' : 0 < b := hb.symm ▸ Nat.mul_pos hp hQ
  have he : p^(3*s) * ((Q^s*η)^3) = b^i * (b^(j+1)*η^3) := by
    rw [← mul_assoc (b^i), ← pow_add, hi, hb, mul_pow, mul_pow,
        ← pow_mul, show s*3 = 3*s by omega, mul_assoc]
  unfold dig
  rw [hr]
  change _ / b^i % b = _
  rw [← Nat.mul_div_mul_left _ (b^i) (pow_pos hp (3*s)), he, mul_comm (p^(3*s)),
      Nat.mul_div_mul_left _ _ (pow_pos hb' i)]

theorem first_mode {p Q k : ℤ} (hp : Prime p) (hQ : ¬ p ∣ Q) (hk : k ≠ 0)
    (hsize : k.natAbs < p.natAbs) (j : ℕ) (w : ℤ) :
    ∃ a : ℤ, (p*Q)^j * (k+p*Q*w) = p^j*a ∧ ¬ p ∣ a := by
  refine ⟨Q^j*(k+p*Q*w), by rw [mul_pow, mul_assoc], ?_⟩
  rw [hp.dvd_mul, dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right p Q) w)]
  rintro (h|h)
  · exact hQ (hp.dvd_of_dvd_pow h)
  · exact hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hsize)

theorem difference (a p z z' r : ℤ) :
    (a+p*r+z)^3 - (a+p*r+z')^3 =
      3*(z-z')*p^2*r^2 + 3*p*((a+z)^2-(a+z')^2)*r + (a+z)^3-(a+z')^3 := by
  ring

/-- Clear the denominator p^(3s). The added term is any quadratic
    coefficient with denominator dividing p^(s-2) in the progression variable. -/
theorem denominator {p a c : ℤ} (hp : Prime p) (h3 : ¬ p ∣ 3)
    (ha : ¬ p ∣ a) (hc : ¬ p ∣ c) (t : ℤ) {s m j v : ℕ}
    (hj : j < s) (hv : v < m) (hm : m ≤ s) (hs : 2 ≤ s) :
    let D := 2*s+m-j-v-2
    s-2 < D ∧
    ∃ R : ℤ, ¬ p ∣ R ∧
      3*(p^j*a)*p^(s-m)*(p^v*c)*p^2 + p^(2*s+2)*t = p^(3*s-D)*R := by
  dsimp only
  let e := j+(s-m)+v+2
  have he : e < 2*s+2 := by unfold e; omega
  have hd : 3*s-(2*s+m-j-v-2) = e := by unfold e; omega
  refine ⟨by omega, 3*a*c + p^(2*s+2-e)*t, ?_, ?_⟩
  · have h : p ∣ p^(2*s+2-e)*t := dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega : 2*s+2-e ≠ 0)) _
    rw [dvd_add_left h, hp.dvd_mul, hp.dvd_mul]
    exact fun h => h.elim (fun h' => h'.elim h3 ha) hc
  · rw [hd, mul_add, ← mul_assoc (p^e) (p^(2*s+2-e)), ← pow_add,
        Nat.add_sub_of_le he.le]
    unfold e
    rw [pow_add, pow_add, pow_add]
    ring

theorem sizes {s m j v r : ℕ} (hs : 10000*m ≤ s) (hm : 0 < m)
    (hjl : 4000*m ≤ j) (hj : j < s) (hv : v < m) (hr : r < 1000*m) :
    let D := 2*s+m-j-v-2
    let n := s-m-1
    500*m ≤ D-2*r ∧ 500*m ≤ n-r ∧ D-2*r + 500*m ≤ 2*(n-r) := by
  dsimp only
  omega

/-- A leave-one-out estimate for a product of nonnegative window tests.
    All weights (including the base measure) are folded into w or drop. -/
theorem leakage {ι κ : Type*} (X : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (drop : κ → ι → ℝ) (ok : ι → Prop) [DecidablePred ok]
    (δ M B : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ j ∈ J, ∀ x ∈ X, 0 ≤ drop j x)
    (ht : M ≤ ∑ x ∈ X, w x) (hu : ∀ j ∈ J, ∑ x ∈ X, drop j x ≤ B)
    (hb : ∀ x ∈ X, ¬ ok x → ∃ j ∈ J, w x ≤ δ * drop j x) :
    M - J.card * (δ * B) ≤ ∑ x ∈ X with ok x, w x := by
  have h : (∑ x ∈ X, w x) ≤ ∑ x ∈ X, ((if ok x then w x else 0) +
      ∑ j ∈ J, δ * drop j x) := by
    refine sum_le_sum fun x hx => ?_
    have hn := fun j hj => mul_nonneg hδ (hd j hj x hx)
    by_cases ho : ok x
    · simp only [ho, ↓reduceIte]
      exact le_add_of_nonneg_right (sum_nonneg hn)
    · simp only [ho, ↓reduceIte, zero_add]
      obtain ⟨j, hj, he⟩ := hb x hx ho
      exact he.trans (single_le_sum hn hj)
  rw [sum_add_distrib, ← sum_filter, sum_comm (s := X) (t := J)] at h
  have h' : (∑ j ∈ J, ∑ x ∈ X, δ * drop j x) ≤ ∑ _j ∈ J, δ * B := by
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hu j hj) hδ
  rw [sum_const, nsmul_eq_mul] at h'
  linarith

end Lumen.Window
