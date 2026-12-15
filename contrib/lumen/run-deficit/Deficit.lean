import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Lumen.RunDeficit

/-- Simultaneous classification from just one open-gap test.
    q is the order, g the gcd, and y the inverse normalized length. -/
theorem classify {q g y H U : ℝ}
    (hgap : min q (max g y) ≤ H ∨ U ≤ min q (max g y)) :
    q ≤ H ∨ (g ≤ H ∧ y ≤ H) ∨ (U ≤ q ∧ U ≤ g) ∨ U ≤ y := by
  rcases hgap with hl | hu
  · rcases min_le_iff.mp hl with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (max_le_iff.mp h))
  · obtain ⟨hq, h⟩ := le_min_iff.mp hu
    rcases le_max_iff.mp h with hg | hy
    · exact Or.inr (Or.inr (Or.inl ⟨hq, hg⟩))
    · exact Or.inr (Or.inr (Or.inr hy))

/-- If all chosen lengths fail the anchor test, their running total
    remains bounded. Excluded positions may be charged at the start. -/
theorem prefixBound {x a : ℝ} (n : ℕ) (f : ℕ → ℝ)
    (start : f 0 = x) (step : ∀ i < n, f (i+1) ≤ 5*f i+a) :
    f n + a/4 ≤ 5^n * (x+a/4) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    rw [pow_succ]
    linarith [step n (by omega)]

/-- A failure of exact alignment forces a large order. Both l and h
    can be signed. m is one less than the alphabet size. -/
theorem orderOrAligned {m h j q d R P l D W : ℤ}
    (hm : q ∣ m) (hd : 0 < d) (hq : 0 < q) (hw : 0 ≤ W)
    (hbin : q ∣ d * (h+j)) (hlift : R*h = -P + l*(m+1))
    (hsize : |-P+l+R*j| ≤ W) (hbig : D*W < q) :
    D ≤ d ∨ R * (h+j*(m+1)) = P*m := by
  by_cases hsmall : D ≤ d
  · exact Or.inl hsmall
  right
  have hv : q ∣ d * (-P+l+R*j) := by
    rw [show d * (-P+l+R*j) = d*(h+j)*R - m*(l*d) by
      linear_combination -d * hlift]
    exact dvd_sub (dvd_mul_of_dvd_left hbin _) (dvd_mul_of_dvd_left hm _)
  have small : |d * (-P+l+R*j)| < |q| := by
    rw [abs_mul, abs_of_pos hd, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left hsize hd.le).trans_lt
      ((mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hw).trans_lt hbig)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at small
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by exact_mod_cast small)
  have e := (mul_eq_zero.mp h0).resolve_left hd.ne'
  linear_combination hlift + (m+1)*e

/-- Per label, after the period cuts, keep all linear occurrences and
    then at most one A or B occurrence if no linear one is present. -/
def first (l a : ℕ) := if l = 0 ∧ a > 0 then 1 else 0

theorem cleaning (l a b : ℕ) :
    let u := first l a
    let v := first (l+u) b
    u ≤ a ∧ v ≤ b ∧ u+v ≤ 1 ∧ l*u = 0 ∧
    (a-u)+(b-v) ≤ (l+a+b)-1 ∧
    (1-(l : ℤ))*(u : ℤ) = u ∧
    |(1-(l : ℤ))-u-v| ≤ (1-(l+a+b) : ℕ) + ((l+a+b)-1 : ℕ) := by
  dsimp [first]
  split_ifs <;> simp [abs_le] <;> try omega
  simp_all

#print axioms classify
#print axioms prefixBound
#print axioms orderOrAligned
#print axioms cleaning
end Lumen.RunDeficit
