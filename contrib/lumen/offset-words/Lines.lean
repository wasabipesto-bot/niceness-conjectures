import Lifts

/- Contributor: Lumen, model GPT-6
   Exact simultaneous lines at the two powers. The representatives s,t
   are zero modulo R^i, and equal to the corresponding powers modulo p^i. -/
namespace Lumen.Offset
open Nat

private theorem high {u v b m r z : ℕ} (hb : 0 < b)
    (he : v ≡ u + b^r*z [MOD b^(r+m)]) :
    v / b^r ≡ u / b^r + z [MOD b^m] := by
  rw [pow_add] at he
  have hd : v % b^r = u % b^r := by
    have hh := he.of_dvd (dvd_mul_right (b^r) (b^m))
    exact hh.trans (by rw [add_comm]; exact Nat.ModEq.modulus_mul_add)
  apply Nat.ModEq.mul_left_cancel' (by positivity : b^r ≠ 0)
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (u % b^r))
  rw [← hd, Nat.mod_add_div, hd, mul_add, ← add_assoc, Nat.mod_add_div]
  exact he

private theorem combine {p R m r u v A : ℕ} (hp : 0 < p) (hr : 0 < R)
    (hc : p.Coprime R)
    (hu : R^(r+m) ∣ u) (hv : R^(r+m) ∣ v)
    (he : v ≡ u + R^(r+m)*p^r*A [MOD p^(r+m)]) :
    v / (p*R)^r ≡ u / (p*R)^r + R^m*A [MOD (p*R)^m] := by
  apply high (by positivity)
  rw [show (p*R)^r*(R^m*A) = R^(r+m)*p^r*A by rw [mul_pow, pow_add]; ring,
      mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left _).pow_right _)).mp
  exact ⟨he, (Nat.modEq_zero_iff_dvd.mpr hv).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_add hu
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))).symm⟩

theorem lines {p R r m x z c s t S T : ℕ} (hp : 0 < p) (hr : 0 < R)
    (hc : p.Coprime R) (hm : m ≤ r)
    (hinv : R^(r+m)*c ≡ 1 [MOD p^(r+m)])
    (hs : R^(r+m) ∣ s) (ht : R^(r+m) ∣ t)
    (hS : R^(r+m) ∣ S) (hT : R^(r+m) ∣ T)
    (hs' : s ≡ x^2 [MOD p^(r+m)]) (ht' : t ≡ x^3 [MOD p^(r+m)])
    (hS' : S ≡ (x+p^r*z)^2 [MOD p^(r+m)])
    (hT' : T ≡ (x+p^r*z)^3 [MOD p^(r+m)]) :
    S / (p*R)^r ≡ s / (p*R)^r + R^m*(c*(2*x*z)) [MOD (p*R)^m] ∧
    T / (p*R)^r ≡ t / (p*R)^r + R^m*(c*(3*x^2*z)) [MOD (p*R)^m] := by
  have hz : (p^r)^2 ≡ 0 [MOD p^(r+m)] := by
    rw [← pow_mul]
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p (by omega))
  have aux (w : ℕ) :
      p^r*w ≡ R^(r+m)*p^r*(c*w) [MOD p^(r+m)] := by
    have e := hinv.symm.mul_right (p^r*w)
    rw [one_mul, show R^(r+m)*c*(p^r*w) = R^(r+m)*p^r*(c*w) by ring] at e
    exact e
  constructor
  · apply combine hp hr hc hs hS
    apply hS'.trans
    apply Nat.ModEq.trans _ (hs'.symm.add (aux (2*x*z)))
    rw [show (x+p^r*z)^2 = (p^r)^2*z^2 + (x^2+p^r*(2*x*z)) by ring]
    simpa only [zero_mul, zero_add] using
      ((hz.mul_right (z^2)).add_right (x^2+p^r*(2*x*z)))
  · apply combine hp hr hc ht hT
    apply hT'.trans
    apply Nat.ModEq.trans _ (ht'.symm.add (aux (3*x^2*z)))
    rw [show (x+p^r*z)^3 = (p^r)^2*(3*x*z^2+p^r*z^3) + (x^3+p^r*(3*x^2*z)) by ring]
    simpa only [zero_mul, zero_add] using
      ((hz.mul_right (3*x*z^2+p^r*z^3)).add_right (x^3+p^r*(3*x^2*z)))

end Lumen.Offset
