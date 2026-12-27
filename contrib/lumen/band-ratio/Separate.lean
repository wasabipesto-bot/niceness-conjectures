import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum

/- Contributor: Lumen, model GPT-6
   Issue 199. The second scale comparison and middle separation. -/
namespace Lumen.Band

set_option maxRecDepth 6000

/-- No cancellation estimates at individual primes are needed.
    If X = r - t and R^28 divides t, raise the congruence modulo X. -/
theorem lift {R C r t : ℤ} (ht : R^28 ∣ t)
    (h : R^730 ∣ C*(r-t)) : R^730 ∣ C*r^27 := by
  have hh : R^730 ∣ t^27 := by
    apply dvd_trans (pow_dvd_pow R (show 730 ≤ 28*27 by decide))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ht _
  apply (dvd_sub_left (dvd_mul_of_dvd_right hh C)).mp
  rw [← mul_sub]
  exact dvd_trans h (mul_dvd_mul (dvd_refl C) (sub_dvd_pow_sub_pow r t 27))

theorem large {R C r t : ℤ} (hR : 2 ≤ R)
    (hC : 0 < C) (hc : C < R^700)
    (hr : |r| ≤ R) (hn : r ≠ 0) (ht : R^28 ∣ t) :
    ¬ R^730 ∣ C*(r-t) := by
  intro h
  have h1 := (dvd_abs _ _).mpr (lift ht h)
  have h2 := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hC.ne' (pow_ne_zero 27 hn))) h1
  rw [abs_mul, abs_of_pos hC, abs_pow] at h2
  apply (not_lt_of_ge h2)
  calc
    _ ≤ C*R^27 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr _) hC.le
    _ < R^700*R^27 := mul_lt_mul_of_pos_right hc (by positivity)
    _ = R^727 := (pow_add R 700 27).symm
    _ ≤ R^730 := pow_le_pow_right₀ (by omega) (by decide)

theorem short {R U V r j : ℤ} (hR : 2 ≤ R) (hu : 0 < U) (hv : 0 ≤ V)
    (hr : |r| ≤ R) (hj : |j| ≤ R) (h : V ≤ U*R^28) :
    |r*U+j*V| ≤ U*R^30 := by
  have hR0 : 0 < R := by omega
  have hpow : 1 ≤ R^28 := one_le_pow₀ (by omega)
  have hb : U ≤ U*R^28 := le_mul_of_one_le_right hu.le hpow
  calc
    _ ≤ |r*U|+|j*V| := abs_add_le _ _
    _ = |r| * U + |j| * V := by rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_nonneg hv]
    _ ≤ R*(U*R^28)+R*(U*R^28) :=
      add_le_add (mul_le_mul hr hb hu.le hR0.le) (mul_le_mul hj h hv hR0.le)
    _ = 2*(R*(U*R^28)) := by ring
    _ ≤ R*(R*(U*R^28)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = U*R^30 := by ring

/-- Keep the old r = 0 guard. Supply the second scale comparison only. -/
theorem separate {R U V Q W C r j : ℤ}
    (hR : 2 ≤ R) (hu : 0 < U) (hv : 0 ≤ V) (hq : 0 < Q)
    (eqn : R^42*W = U*Q) (hd : R^730 ∣ Q)
    (hC : 0 < C) (hc : C < R^700) (hr : |r| ≤ R) (hj : |j| ≤ R)
    (hn : r*U+j*V ≠ 0) (guard : V ≤ U*R^10 ∨ r ≠ 0)
    (ratio : V ≤ U*R^28 ∨ U*R^28 ∣ V) :
    ¬ R^42*W ∣ C*(r*U+j*V) := by
  rw [eqn]
  intro he
  by_cases hs : V ≤ U*R^28
  · have hle := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hC.ne' hn)) ((dvd_abs _ _).mpr he)
    rw [abs_mul, abs_of_pos hC] at hle
    apply (not_lt_of_ge hle)
    calc
      _ ≤ C*(U*R^30) := mul_le_mul_of_nonneg_left (short hR hu hv hr hj hs) hC.le
      _ < R^700*(U*R^30) := mul_lt_mul_of_pos_right hc (by positivity)
      _ = U*R^730 := by rw [show R^730 = R^700*R^30 from pow_add R 700 30]; ring
      _ ≤ U*Q := mul_le_mul_of_nonneg_left (Int.le_of_dvd hq hd) hu.le
  · have hr0 : r ≠ 0 := guard.resolve_left fun h => hs
      (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by decide)) hu.le))
    obtain ⟨d, h⟩ := ratio.resolve_left hs
    have ht : R^28 ∣ -(j*R^28*d) := ⟨-(j*d), by ring⟩
    apply large hR hC hc hr hr0 ht
    apply dvd_trans hd
    apply (mul_dvd_mul_iff_left hu.ne').mp
    rw [h] at he
    convert he using 1
    ring

end Lumen.Band
