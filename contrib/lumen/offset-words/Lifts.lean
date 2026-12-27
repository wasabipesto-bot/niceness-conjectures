import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   Congruences for the block projection and its residue classes. -/
namespace Lumen.Offset

/-- The same simple root estimate is used in the two Fourier calculations,
    after removing the common p-power of the two frequencies. -/
theorem unique {p u v a b k : ℕ} (hp : p.Prime) (h : 3 < p)
    (hk : 1 ≤ k) (huv : ¬ (p ∣ u ∧ p ∣ v)) (ha : ¬p ∣ a) (hb : ¬p ∣ b)
    (h1 : p^k ∣ a*(2*u+3*v*a)) (h2 : p^k ∣ b*(2*u+3*v*b)) :
    a ≡ b [MOD p^k] := by
  have h3 : ¬p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
  have h4 : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have h5 := ((hp.coprime_iff_not_dvd.mpr ha).pow_left k).dvd_of_dvd_mul_left h1
  have h6 := ((hp.coprime_iff_not_dvd.mpr hb).pow_left k).dvd_of_dvd_mul_left h2
  have hv : ¬p ∣ v := by
    intro hv'
    have hd : p ∣ 2*u+3*v*a := dvd_trans (dvd_pow_self _ (by omega)) h5
    have hd' : p ∣ 3*v*a := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv' _) _
    have hu := (Nat.dvd_add_left hd').mp hd
    exact huv ⟨(hp.dvd_mul.mp hu).resolve_left h4,hv'⟩
  have hc : p.Coprime (3*v) := hp.coprime_iff_not_dvd.mpr
    (fun hd => (hp.dvd_mul.mp hd).elim h3 hv)
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left k)
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2*u))
  exact (Nat.modEq_zero_iff_dvd.mpr h5).trans (Nat.modEq_zero_iff_dvd.mpr h6).symm

/-- Translating the top l digits through their offset class. -/
theorem subgroup {p R m l : ℕ} (hl : l ≤ m) :
    (p*R)^(m-l) * R^l = p^(m-l)*R^m := by
  rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

/-- With the lower r letters fixed, the residual constraint on the
    continuation is one class modulo R^(n-r+1). -/
theorem continuation {p R r n w x y : ℕ} (hR : 0 < R) (hpr : R.Coprime p)
    (hr : r ≤ n) :
    w + (p*R)^r*x ≡ w + (p*R)^r*y [MOD R^(n+1)] ↔
      x ≡ y [MOD R^(n-r+1)] := by
  have he : R^(n+1) = R^r * R^(n-r+1) := by rw [← pow_add, show r+(n-r+1)=n+1 by omega]
  rw [mul_comm p R, mul_pow, mul_assoc, mul_assoc, he]
  constructor
  · intro h
    have h' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl w) h
    exact Nat.ModEq.cancel_left_of_coprime
      ((hpr.pow_right r).pow_left (n-r+1))
      (Nat.ModEq.mul_left_cancel' (by positivity : R^r ≠ 0) h')
  · intro h
    exact ((h.mul_left (p^r)).mul_left' (R^r)).add_left w

/-- Two choices at the next position have the same continuation class
    exactly when they have the same offset. -/
theorem offset {p R n w x y : ℕ} (hR : 0 < R) (hpr : R.Coprime p) :
    w + (p*R)^n*x ≡ w + (p*R)^n*y [MOD R^(n+1)] ↔ x ≡ y [MOD R] := by
  simpa using (continuation (w := w) (x := x) (y := y) hR hpr (le_refl n))

end Lumen.Offset
