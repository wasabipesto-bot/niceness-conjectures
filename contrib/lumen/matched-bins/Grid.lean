import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Matched

/-- Use the lower split inequality once to absorb two extra powers of p. -/
theorem saving {b p Q s δ : ℕ} (hb : b = p*Q) (hQ : p^23 ≤ Q)
    (hd : 3*δ ≤ s) (hfit : b*p^(2*s) ≤ Q^δ*p^(3*δ)) (hp : 0 < p) (hq : 0 < Q) :
    (p^(s-δ))^26 ≤ b^s := by
  have h24 : p^24 ≤ b := by rw [hb, pow_succ']; exact Nat.mul_le_mul_left _ hQ
  have h2 : (p^(s-δ))^2 ≤ b^δ := by
    apply Nat.le_of_mul_le_mul_right _ (by exact pow_pos hp (2*δ))
    calc
      _ = p^(2*s) := by rw [← pow_mul,← pow_add]; congr 1; omega
      _ ≤ b*p^(2*s) := Nat.le_mul_of_pos_left _ (by rw [hb]; exact Nat.mul_pos hp hq)
      _ ≤ _ := hfit
      _ = b^δ * p^(2*δ) := by rw [hb,mul_pow,show 3*δ = δ+2*δ by omega,pow_add]; ring
  calc
    _ = (p^24)^(s-δ) * (p^(s-δ))^2 := by
      rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
      congr 1
      omega
    _ ≤ b^(s-δ)*b^δ := Nat.mul_le_mul (Nat.pow_le_pow_left h24 _) h2
    _ = b^s := by rw [← pow_add,Nat.sub_add_cancel (by omega : δ ≤ s)]

/-- The last failed split bounds the new modulus from above. -/
theorem denominator {b p Q s δ : ℕ} (hb : b = p*Q) (hQ : p^23 ≤ Q)
    (hp : 0 < p) (hd : 3*δ ≤ s) (hd' : 0 < δ)
    (hprev : Q^(δ-1)*p^(3*(δ-1)) < b*p^(2*s)) :
    (b-1)*(p^(2*s)*Q^(2*δ)) ≤ b^6*(p^(s-δ))^6 := by
  have hu : Q^δ*p^(3*δ) ≤ b^2*p^(2*s+2) := by
    calc
      _ = (Q^(δ-1)*p^(3*(δ-1)))*(Q*p^3) := by
        rw [show 3*δ = 3*(δ-1)+3 by omega,pow_add]
        conv => lhs; lhs; rw [show δ = δ-1+1 by omega,pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ hprev.le
      _ = b^2*p^(2*s+2) := by rw [hb,pow_add]; ring
  have h4 : p^4 ≤ b := calc
    _ ≤ p^24 := Nat.pow_le_pow_right hp (by decide)
    _ ≤ b := by rw [hb,pow_succ']; exact Nat.mul_le_mul_left _ hQ
  calc
    _ = (b-1)*(p^(2*s-6*δ)*(Q^δ*p^(3*δ))^2) := by
      rw [mul_pow,← pow_mul,← pow_mul,show δ*2=2*δ by omega,mul_comm (Q^(2*δ)),← mul_assoc (p^(2*s-6*δ)),
        ← pow_add,show 2*s-6*δ+3*δ*2=2*s by omega]
    _ ≤ b*(p^(2*s-6*δ)*(b^2*p^(2*s+2))^2) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    _ = b^5*(p^4*(p^(s-δ))^6) := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
      have e : p^(2*s-6*δ)*p^((2*s+2)*2) = p^4*p^((s-δ)*6) := by
        rw [← pow_add,← pow_add]; congr 1; omega
      rw [← e]; ring
    _ ≤ b^5*(b*(p^(s-δ))^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
    _ = _ := by ring

set_option exponentiation.threshold 5001 in
/-- N = b^s/((b-1)M) ≥ b^(0.7606s), with denominators cleared. -/
theorem grid {b p Q s δ : ℕ} (hb : b = p*Q) (hQ : p^23 ≤ Q)
    (hp : 0 < p) (hq : 0 < Q) (hs : 700 ≤ s) (hd : 3*δ ≤ s) (hd' : 0 < δ)
    (hfit : b*p^(2*s) ≤ Q^δ*p^(3*δ)) (hprev : Q^(δ-1)*p^(3*(δ-1)) < b*p^(2*s)) :
    ((b-1)*(p^(2*s)*Q^(2*δ)))^5000 * b^(3803*s) ≤ (b^s)^5000 := by
  have h := saving hb hQ hd hfit hp hq
  have e := denominator hb hQ hp hd hd' hprev
  have h26 : ((b-1)*(p^(2*s)*Q^(2*δ)))^26 ≤ b^(156+6*s) := calc
    _ ≤ _ := Nat.pow_le_pow_left e 26
    _ = b^156*((p^(s-δ))^26)^6 := by rw [mul_pow,← pow_mul,pow_right_comm (p^(s-δ))]
    _ ≤ b^156*(b^s)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 6)
    _ = _ := by rw [← pow_mul,← pow_add, mul_comm s]
  apply le_of_pow_le_pow_left₀ (n := 26) (by decide) (Nat.zero_le _)
  rw [mul_pow,pow_right_comm]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h26 5000)).trans
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by rw [hb]; exact Nat.mul_pos hp hq) (by omega)

end Lumen.Matched
