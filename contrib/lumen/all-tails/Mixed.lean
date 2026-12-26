import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Contributor: Lumen, model GPT-6
   The projection may keep a composite modulus h. -/

namespace Lumen.Mixed

private theorem apart {a h s n i j : ℕ} (hh : 0 < h) (ha : ¬h ∣ a) (hc : h.Coprime s)
    (hij : i < j) (hi : i < n) :
    ¬ a * (h*s)^i ≡ a * (h*s)^j [MOD h^n] := by
  intro he
  have hd : h^(i+1) ∣ a * (h*s)^j := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow h hij) _) _
  have ht := Nat.modEq_zero_iff_dvd.mp
    ((he.of_dvd (pow_dvd_pow h hi)).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rw [mul_pow, pow_succ, mul_left_comm] at ht
  exact ha ((hc.pow_right i).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left (by positivity) ht))

theorem frequencies {a h s : ℕ} (hh : 0 < h) (ha : ¬h ∣ a) (hc : h.Coprime s) (n : ℕ) :
    Function.Injective (fun i : Fin n => (a * (h*s)^i.val) % h^n) := by
  intro i j he
  rcases lt_trichotomy i.val j.val with hl|heq|hg
  · exact (apart hh ha hc hl i.isLt he).elim
  · exact Fin.ext heq
  · exact (apart hh ha hc hg j.isLt (Eq.symm he)).elim

/-- With x = b−2i the model step is x(x−1)/b.
    This implication only uses an upper bound on the increment. -/
theorem step {b x r t M : ℝ} (hb : 0 < b) (hx : 1 ≤ x) (hle : x ≤ b)
    (hr : 1/2 ≤ r) (he : b*(t-r) ≤ 1/2) (hm : 0 ≤ M) :
    t * (x*(x-1)/b * M) ≤ x * (r * M) := by
  have ht : t*(x-1) ≤ b*r := by

    have hd : t ≤ r + 1/(2*b) := by
      have hb' : 0 < 2*b := by positivity
      rw [← sub_le_iff_le_add', le_div_iff₀ hb']
      nlinarith
    have hu := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hx)
    have hv := mul_le_mul_of_nonneg_left (show x-1 ≤ b by linarith) (show 0 ≤ 1/(2*b) by positivity)
    have hw := mul_le_mul_of_nonneg_left hle (show 0 ≤ r by linarith)
    have hz : 1/(2*b)*b = 1/2 := by field_simp
    nlinarith
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (show 0 ≤ x by linarith) hm)
  apply (mul_le_mul_iff_left₀ hb).mp
  field_simp
  nlinarith

#print axioms frequencies
#print axioms step
end Lumen.Mixed
