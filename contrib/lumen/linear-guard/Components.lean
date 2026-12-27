import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   Low start and Proposition TV with arbitrarily many components. -/
namespace Lumen.LinearGuard
open Finset

theorem start {p e : ℕ} (hp : p.Prime) (he : 2^200 ≤ p^e) :
    1000 * (2*1152+10)^2 ≤ p^((e+2)/3) / 4 := by
  have h : (2^66)^3 ≤ (p^((e+2)/3))^3 := by
    rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 66*3 ≤ 200)).trans
      (he.trans (Nat.pow_le_pow_right hp.pos (by omega)))
  have h' := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h
  exact le_trans (by decide : 1000*(2*1152+10)^2 ≤ 2^66/4) (Nat.div_le_div_right h')

private theorem linear_le {m : ℕ} (hm : 192 ≤ m) : 6*m+1 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih => rw [pow_succ]; omega

/-- Charge each factor separately, then multiply with no prefactor. -/
theorem one {m r p e : ℕ} (hm : 192 ≤ m) (hr : r ≤ 6*m) (hp : p.Prime)
    (he : 2^200 ≤ p^e) : ((p^e)^r).divisors.card ^ 16 ≤ (p^e)^m := by
  rw [← pow_mul, Nat.divisors_prime_pow hp, card_map, card_range]
  have hpe : e+1 ≤ p^e := by
    exact (Nat.lt_two_pow_self (n := e)).trans_le (Nat.pow_le_pow_left hp.two_le e)
  have haux : e*r+1 ≤ p^e*2^m := by
    calc
      _ ≤ (e+1)*(r+1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul hpe ((Nat.add_le_add_right hr 1).trans (linear_le hm))
  have h2 : 2^(m*16) ≤ (p^e)^(m-16) := by
    apply le_trans _ (Nat.pow_le_pow_left he (m-16))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (p^e*2^m)^16 := Nat.pow_le_pow_left haux _
    _ = (p^e)^16 * 2^(m*16) := by rw [mul_pow, pow_mul]
    _ ≤ (p^e)^16 * (p^e)^(m-16) := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [← pow_add, show 16+(m-16) = m by omega]

/-- Submultiplicativity as used in joint-retention/Retention.lean. -/
private theorem tau_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  let S := a.divisors ×ˢ b.divisors
  have sub : (a*b).divisors ⊆ S.image (fun x => x.1*x.2) := by
    intro k hk
    obtain ⟨i,j,hi,hj,e⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hk).1
    exact mem_image.mpr ⟨(i,j), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi, ha⟩, Nat.mem_divisors.mpr ⟨hj,hb⟩⟩, e⟩
  exact (card_le_card sub).trans (card_image_le.trans (le_of_eq (card_product _ _)))

theorem tv {b m r : ℕ} (hb : b ≠ 0) (hm : 192 ≤ m) (hr : r ≤ 6*m)
    (size : ∀ p : ℕ, p.Prime → p ∣ b → 2^200 ≤ p^b.factorization p) :
    (b^r).divisors.card ^ 16 ≤ b^m := by
  let F := fun p : ℕ => p^b.factorization p
  suffices h : ∀ s : Finset ℕ, s ⊆ b.primeFactors →
      ((∏ p ∈ s, F p)^r).divisors.card ^ 16 ≤ (∏ p ∈ s, F p)^m by
    have h' := h b.primeFactors (by rfl)
    unfold F at h'
    rwa [← Nat.prod_primeFactors_pow_factorization hb] at h'
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    intro sub
    obtain ⟨hp,hpb,_⟩ := Nat.mem_primeFactors.mp (sub (mem_insert_self p s))
    have sub' : s ⊆ b.primeFactors := (subset_insert _ _).trans sub
    have hf : F p ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hs : (∏ q ∈ s, F q) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      exact fun q hq => pow_ne_zero _ (Nat.mem_primeFactors.mp (sub' hq)).1.ne_zero
    rw [prod_insert hps, mul_pow, mul_pow]
    apply le_trans (Nat.pow_le_pow_left
      (tau_mul _ _ (pow_ne_zero r hf) (pow_ne_zero r hs)) 16)
    rw [mul_pow]
    exact Nat.mul_le_mul (one hm hr hp (size p hp hpb)) (ih sub')

end Lumen.LinearGuard
