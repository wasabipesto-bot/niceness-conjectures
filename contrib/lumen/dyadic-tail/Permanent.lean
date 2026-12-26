import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6
   The factorial gain for the upper block. No hypothesis on random tree paths. -/

open Finset
open scoped ComplexConjugate
namespace Lumen.Dyadic

private theorem apart {a q n i j : ℕ} (ha : Odd a) (hq : Odd q)
    (hij : i < j) (hi : i < n) :
    ¬ a * (2*q)^i ≡ a * (2*q)^j [MOD 2^n] := by
  intro h
  have hd : 2^(i+1) ∣ a * (2*q)^j := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 hij) _) _
  have hh := Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (pow_dvd_pow 2 hi)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rw [mul_pow, pow_succ, mul_left_comm] at hh
  exact (ha.mul (hq.pow)).not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity) hh)

theorem frequencies {a q : ℕ} (ha : Odd a) (hq : Odd q) (n : ℕ) :
    Function.Injective (fun i : Fin n => (a * (2*q)^i.val) % 2^n) := by
  intro i j h
  rcases lt_trichotomy i.val j.val with hl|he|hg
  · exact (apart ha hq hl i.isLt h).elim
  · exact Fin.ext he
  · exact (apart ha hq hg j.isLt (Eq.symm h)).elim

variable {n M : ℕ}
def tensor (f : Fin n → Fin M → ℂ) (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin M) :=
  ∏ i, f (σ i) (x i)

def symSum (f : Fin n → Fin M → ℂ) (x : Fin n → Fin M) :=
  ∑ σ : Equiv.Perm (Fin n), tensor f σ x

def Orthogonal (f : Fin n → Fin M → ℂ) : Prop :=
  ∀ i j, (∑ z, f i z * conj (f j z)) = if i = j then (M : ℂ) else 0

theorem pair (f : Fin n → Fin M → ℂ) (h : Orthogonal f) (σ τ : Equiv.Perm (Fin n)) :
    (∑ x, tensor f σ x * conj (tensor f τ x)) = if σ = τ then (M : ℂ)^n else 0 := by
  unfold tensor
  simp only [map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => f (σ i) z * conj (f (τ i) z))]
  unfold Orthogonal at h
  simp_rw [h]
  split
  · next he => subst τ; simp
  · next he =>
      have : ∃ i, σ i ≠ τ i := by
        by_contra! ht
        exact he (Equiv.ext ht)
      obtain ⟨i, hi⟩ := this
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem factorial_sum (f : Fin n → Fin M → ℂ) (h : Orthogonal f) :
    (∑ x, symSum f x * conj (symSum f x)) = (n.factorial : ℂ) * M^n := by
  unfold symSum
  simp only [map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  have aux (σ : Equiv.Perm (Fin n)) :
      (∑ x, ∑ τ, tensor f τ x * conj (tensor f σ x)) = (M : ℂ)^n := by
    rw [sum_comm]
    simp_rw [pair f h]
    simp
  simp_rw [aux]
  simp [Fintype.card_perm]

theorem mean_square (f : Fin n → Fin M → ℂ) (h : Orthogonal f) :
    (∑ x, ‖symSum f x / (n.factorial : ℂ)‖ ^ 2) = (M : ℝ)^n / n.factorial := by
  have he := factorial_sum f h
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  have he' : (∑ x, ‖symSum f x‖ ^ 2) = (n.factorial : ℝ) * M^n := by
    apply Complex.ofReal_injective
    rw [show Complex.ofReal (∑ x, ‖symSum f x‖ ^ 2) = ∑ x, Complex.ofReal (‖symSum f x‖ ^ 2) from map_sum Complex.ofRealHom _ _]
    push_cast at he ⊢
    exact he
  simp only [Complex.norm_div, Complex.norm_natCast, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul, he']
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

#print axioms frequencies
#print axioms mean_square
end Lumen.Dyadic
