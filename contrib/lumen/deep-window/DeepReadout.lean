import Pinned
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep
open Niceness

variable {p Q s δ m a b x y i η h : ℕ}

/-- Separate a lower block from the next block without discarding the carry. -/
theorem splitMod : x ≡ y [MOD a*b] ↔ x ≡ y [MOD a] ∧ x/a ≡ y/a [MOD b] := by
  constructor
  · intro he
    exact ⟨he.of_mul_right b, by
      unfold Nat.ModEq at *
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, he]⟩
  · rintro ⟨h₁,h₂⟩
    unfold Nat.ModEq
    apply Nat.ext_div_modEq (n := a)
    · rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self]
      exact h₂
    · exact ((Nat.mod_modEq x (a*b)).of_mul_right b).trans
        (h₁.trans ((Nat.mod_modEq y (a*b)).of_mul_right b).symm)

theorem digit_eq (hc : x ≡ y [MOD b^s]) (hi : i < s) : dig b x i = dig b y i := by
  have he := hc.of_dvd (pow_dvd_pow b hi)
  rw [pow_succ] at he
  exact (splitMod.mp he).2

theorem low_eq (hc : x ≡ y [MOD b^s]) : lowDigits b x s = lowDigits b y s := by
  apply List.map_congr_left
  exact fun _ hi => digit_eq hc (List.mem_range.mp hi)

def zeta (p Q s δ η x : ℕ) := η + p^s * Q^δ * x

/-- Untruncated. Only the low s letters are used by joinWindow. -/
def readout (p Q s δ z : ℕ) := Q^(s-3*δ) * z^3 / p^(2*s)

theorem factor (hd : 3*δ ≤ s) (p Q η x : ℕ) :
    x * (p*Q)^s + Q^(s-δ)*η = Q^(s-δ) * zeta p Q s δ η x := by
  unfold zeta
  rw [mul_pow,show Q^s = Q^(s-δ)*Q^δ by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  ring

theorem quotient (hq : 0 < Q) (hd : 3*δ ≤ s) (p η x : ℕ) :
    (x*(p*Q)^s + Q^(s-δ)*η)^3 / (p*Q)^(2*s) =
      readout p Q s δ (zeta p Q s δ η x) := by
  rw [factor hd, mul_pow, ← pow_mul, mul_pow p Q, mul_comm (p^(2*s)),
      show (s-δ)*3 = 2*s+(s-3*δ) by omega, pow_add, mul_assoc,
      Nat.mul_div_mul_left _ _ (pow_pos hq _)]
  rfl

theorem locality (co : p.Coprime Q) (δ s m : ℕ)
    (hp : x ≡ y [MOD p^(2*s+m)]) (hq : x ≡ y [MOD Q^(m-(s-3*δ))]) :
    readout p Q s δ x ≡ readout p Q s δ y [MOD (p*Q)^m] := by
  suffices hc : Q^(s-3*δ)*x^3 ≡ Q^(s-3*δ)*y^3 [MOD p^(2*s)*(p*Q)^m] from
    (splitMod.mp hc).2
  rw [mul_pow, ← mul_assoc, ← pow_add]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left _).pow_right _)).mp
  refine ⟨(hp.pow 3).mul_left _, ?_⟩
  have hh := (hq.pow 3).mul_left' (Q^(s-3*δ))
  rw [← pow_add] at hh
  exact hh.of_dvd (pow_dvd_pow _ (by omega))

theorem translated (co : p.Coprime Q) (hd : 3*δ ≤ s)
    (hx : x ≡ h [MOD p^(2*s)*Q^(2*δ)]) (η : ℕ) :
    readout p Q s δ (zeta p Q s δ η x) ≡
      readout p Q s δ (zeta p Q s δ η h) [MOD (p*Q)^s] := by
  apply locality co
  · have hc := ((hx.of_mul_right _).mul_left' (p^s)).mul_left (Q^δ)
    rw [← pow_add,show s+2*s = 2*s+s by omega, ← mul_assoc, ← mul_assoc,
        mul_comm (Q^δ) (p^s)] at hc
    exact hc.add_left _
  · have hc := ((hx.of_mul_left _).mul_left' (Q^δ)).mul_left (p^s)
    rw [← pow_add,show δ+2*δ = s-(s-3*δ) by omega, ← mul_assoc, ← mul_assoc] at hc
    exact hc.add_left _

theorem window (co : p.Coprime Q) (hq : 0 < Q) (hd : 3*δ ≤ s)
    (hs : rootLen (p*Q) = 2*s) (hx : x ≡ h [MOD p^(2*s)*Q^(2*δ)]) (η : ℕ) :
    joinWindow (p*Q) x (Q^(s-δ)*η) =
      lowDigits (p*Q) (readout p Q s δ (zeta p Q s δ η h) % (p*Q)^s) s := by
  rw [low_eq (Nat.mod_modEq _ _), ← low_eq (translated co hd hx η), ← quotient hq hd]
  unfold joinWindow lowDigits
  simp only [hs,show 2*s/2 = s by omega]
  apply List.map_congr_left
  intro i _
  unfold dig
  rw [pow_add,Nat.div_div_eq_div_mul]

theorem low_power (co : p.Coprime Q) (hd : 3*δ ≤ s)
    (he : η ≡ Q^δ*y [MOD p^s]) (x d : ℕ) (ht : 2 ≤ d) :
    lowDigits (p*Q) ((x*(p*Q)^s + Q^(s-δ)*η)^d) s =
      lowDigits (p*Q) ((Q^s*y)^d) s := by
  apply low_eq
  have hh : x*(p*Q)^s + Q^(s-δ)*η ≡ Q^(s-δ)*η [MOD (p*Q)^s] := by
    rw [Nat.add_modEq_right_iff]
    exact dvd_mul_left _ _
  refine (hh.pow d).trans ?_
  rw [mul_pow p Q]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((co.pow_left _).pow_right _)).mp
  constructor
  · have hc := he.mul_left (Q^(s-δ))
    rw [← mul_assoc, ← pow_add,Nat.sub_add_cancel (by omega)] at hc
    exact hc.pow d
  · rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    have aux (k : ℕ) (hk : s ≤ k*2) : Q^s ∣ Q^(k*d) :=
      pow_dvd_pow _ (hk.trans (Nat.mul_le_mul_left _ ht))
    exact (dvd_mul_of_dvd_left (aux (s-δ) (by omega)) _).modEq_zero_nat.trans
      (dvd_mul_of_dvd_left (aux s (by omega)) _).zero_modEq_nat

end Lumen.Deep
