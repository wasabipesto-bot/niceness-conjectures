import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Period and cancellation identities for issue 173. -/
namespace Lumen.Periods

def poly (T U x : ℕ) := T^2*x^3 + 3*T*U*x^2 + 3*U^2*x

theorem normalize (T U x : ℕ) :
    (T*x+U)^3 = U^3 + T*poly T U x := by unfold poly; ring

/-- For p dividing T, variation of the normalized cube is
injective up to one factor of three. -/
theorem close {p T U x h k : ℕ} (hp : p.Prime) (ht : p ∣ T)
    (hu : ¬p ∣ U) (he : poly T U x ≡ poly T U (x+h) [MOD p^k]) :
    p^k ∣ 3*h := by
  have eq : poly T U (x+h) = poly T U x +
      h*(3*U^2 + T*(3*T*x^2+3*T*x*h+T*h^2+6*U*x+3*U*h)) := by
    unfold poly
    ring
  rw [eq] at he
  have hd := (Nat.modEq_iff_dvd' (by omega)).mp he
  rw [Nat.add_sub_cancel_left] at hd
  have hh := hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hu).pow_right 2)
  by_cases h3 : p ∣ 3
  · have : p = 3 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_three (m := 1) (by simpa)
    subst p
    obtain ⟨w, rfl⟩ := ht
    let v := w*(3*w*x^2+3*w*x*h+w*h^2+2*U*x+U*h)
    have ef : h*(3*U^2 + 3*w*(3*(3*w)*x^2+3*(3*w)*x*h+3*w*h^2+6*U*x+3*U*h)) =
        3*h*(U^2+3*v) := by unfold v; ring
    rw [ef] at hd
    have hn : ¬3 ∣ U^2+3*v := by rw [Nat.dvd_add_left (dvd_mul_right 3 v)]; exact hh
    exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right hd
  · have hn : ¬p ∣ 3*U^2 + T*(3*T*x^2+3*T*x*h+T*h^2+6*U*x+3*U*h) := by
      rw [Nat.dvd_add_left (dvd_mul_of_dvd_left ht _)]
      exact fun h' => hh ((hp.dvd_mul.mp h').resolve_left h3)
    exact dvd_mul_of_dvd_right
      (((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right hd) _

/-- Exact step numerator before reducing modulo one. -/
theorem step (u T x b j : ℕ) :
    (T*(x+b*j)+u)^3 = (T*x+u)^3 +
      b*T*(3*j*(2*x*u*T+u^2) + T^2*(3*j*x^2+3*b*j^2*x+b^2*j^3)
       + 3*b*j^2*T*u) := by ring

/-- When x = r+bk and T divides b the only potentially nonintegral
part of the step has this residue modulo T². -/
theorem rotation (u T r k l j : ℕ) :
    3*j*(2*(r+T*l*k)*u*T+u^2) + 3*(T*l)*j^2*T*u ≡
      3*j*u*(2*r*T+u) [MOD T^2] := by
  rw [show 3*j*(2*(r+T*l*k)*u*T+u^2) + 3*(T*l)*j^2*T*u =
    3*j*u*(2*r*T+u) + T^2*(6*j*l*k*u+3*l*j^2*u) by ring]
  exact Nat.ModEq.symm (Nat.modEq_iff_dvd' (by omega) |>.mpr
    (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _))

theorem zeroStep {u T r j : ℕ} (hu : T.Coprime u)
    (hz : T^2 ∣ 3*j*u*(2*r*T+u)) : T^2 ∣ 3*j := by
  have hv : T.Coprime (2*r*T+u) := by
    apply Nat.coprime_of_dvd
    intro p hp ht
    rw [Nat.dvd_add_right (dvd_mul_of_dvd_right ht (2*r))]
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left ht hu)
  exact (hu.pow_left 2).dvd_of_dvd_mul_right ((hv.pow_left 2).dvd_of_dvd_mul_right hz)

/-- Write b = g*t and u = g*v in reduced coordinates.
The exact cubic coefficient bounds the denominator of u/b. -/
theorem cubicDenom {g t v D : ℕ} (hg : 0 < g) (hd : 0 < D)
    (hc : t.Coprime v) (he : g*t ∣ D*(g*v)^3) :
    t^3 ≤ D*(g*t)^2 := by
  rw [show D*(g*v)^3 = g*((D*g^2)*v^3) by ring] at he
  have ht := (hc.pow_right 3).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hg he)
  have hle := Nat.le_of_dvd (by positivity) ht
  calc
    t^3 = t * t^2 := by ring
    _ ≤ D*g^2 * t^2 := Nat.mul_le_mul_right _ hle
    _ = D*(g*t)^2 := by ring

/-- Both signs of the residual are allowed. Here A = 3*D*(y-y₀). -/
theorem quadraticRound {g t v A z r : ℕ} (hg : 0 < g) (hc : t.Coprime v)
    (he : A*(g*v)^2 = z*(g*t)^2 + r ∨ z*(g*t)^2 = A*(g*v)^2 + r)
    (hr : r*t^2 < (g*t)^2) : r = 0 ∧ t^2 ∣ A := by
  rw [mul_pow g v, mul_pow g t, ← mul_assoc, ← mul_assoc] at he
  rw [mul_pow] at hr
  have ha : g^2 ∣ A*g^2*v^2 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz : g^2 ∣ z*g^2*t^2 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hh : g^2 ∣ r := by
    rcases he with h | h
    · exact (Nat.dvd_add_iff_right hz).mpr (h ▸ ha)
    · exact (Nat.dvd_add_iff_right ha).mpr (h ▸ hz)
  have h0 := Nat.eq_zero_of_dvd_of_lt hh (Nat.lt_of_mul_lt_mul_right hr)
  refine ⟨h0, (hc.pow 2 2).dvd_of_dvd_mul_right ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < g^2 by positivity)
  use z
  have h1 : A*g^2*v^2 = z*g^2*t^2 := by omega
  calc
    _ = A*g^2*v^2 := by ring
    _ = z*g^2*t^2 := h1
    _ = _ := by ring

#print axioms normalize
#print axioms close
#print axioms step
#print axioms rotation
#print axioms zeroStep
#print axioms cubicDenom
#print axioms quadraticRound
end Lumen.Periods
