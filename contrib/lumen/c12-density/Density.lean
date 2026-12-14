import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The spacing and repeated-label estimates used in PROOF.md.
   The hypotheses here are local. No Fourier estimate is assumed proved
   in this file. -/

namespace Lumen.EffectiveDensity

/-- Two bins in a window with reduced denominator at most D coincide.
    Here n = m / gcd(X,m). -/
theorem spacing {n h i j r s J D : ℤ} (hr : 0 < r) (hs : 0 < s)
    (ri : n ∣ (h + i)*r) (sj : n ∣ (h + j)*s)
    (hi : |i| ≤ J) (hj : |j| ≤ J)
    (rd : r ≤ D) (sd : s ≤ D) (small : 2*J*D^2 < n) : i = j := by
  have hd : n ∣ (i-j)*r*s := by
    rw [show (i-j)*r*s = (h+i)*r*s - (h+j)*s*r by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ri _) (dvd_mul_of_dvd_left sj _)
  have bound : |(i-j)*r*s| < |n| := calc
    _ = |i-j| * r*s := by rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hs]
    _ ≤ (|i|+|j|)*r*s := by gcongr; exact abs_sub i j
    _ ≤ (J+J)*D*D := by
      have hj' : 0 ≤ J := (abs_nonneg i).trans hi
      have hd' : 0 ≤ D := hr.le.trans rd
      gcongr
    _ = 2*J*D^2 := by ring
    _ < n := small
    _ ≤ |n| := le_abs_self _
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at bound
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by exact_mod_cast bound)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hs.ne')).resolve_right hr.ne')

/-- At a label of multiplicity l the square of the idempotence error
    of 1-l costs at most H³ times the excess of that label. -/
theorem defect (l : ℕ) (H : ℝ) (hl : (l : ℝ) ≤ H) :
    ((1 - (l : ℝ)) - (1 - (l : ℝ))^2)^2 ≤ H^3 * ((l - 1 : ℕ) : ℝ) := by
  cases l with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, Nat.cast_succ]
    rw [Nat.cast_succ] at hl
    have hn : (n : ℝ) ≤ H := by linarith
    have hH : 0 ≤ H := le_trans (by positivity) hn
    calc
      _ = ((n : ℝ)+1)^2 * n * n := by ring
      _ ≤ H^2 * H * n := by gcongr
      _ = H^3 * n := by ring

theorem defect_sum {ι : Type} (S : Finset ι) (l : ι → ℕ)
    (H : ℝ) (hl : ∀ i ∈ S, (l i : ℝ) ≤ H) :
    ∑ i ∈ S, ((1 - (l i : ℝ)) - (1 - (l i : ℝ))^2)^2 ≤
      H^3 * ∑ i ∈ S, ((l i - 1 : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => defect (l i) H (hl i hi)

/-- The discrepancy remaining after deleting d occurrences of a label
    of total multiplicity a is charged to its original excess or absence,
    and d. Summing gives the estimate used in (7). -/
theorem edit (a d : ℕ) (hd : d ≤ a) :
    |1 - ((a - d : ℕ) : ℝ)| ≤
      ((1 - a : ℕ) : ℝ) + ((a - 1 : ℕ) : ℝ) + d := by
  rw [Nat.cast_sub hd]
  cases a with
  | zero =>
    obtain rfl : d = 0 := by omega
    simp
  | succ n =>
    rw [Nat.succ_sub_one, Nat.cast_succ, Nat.sub_eq_zero_of_le (by omega : 1 ≤ n+1)]
    simp only [Nat.cast_zero]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) d],
      by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

#print axioms spacing
#print axioms defect_sum
#print axioms edit

end Lumen.EffectiveDensity
