import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   The cut window and the uncompressed height. -/
namespace Lumen.LinearGuard

noncomputable def guard (η : ℝ) (b : ℕ) : ℕ := ⌊3 * η * (↑((b+3)/5 : ℕ) : ℝ)⌋₊
noncomputable def height (C : ℝ) (b : ℕ) : ℕ := ⌊Real.exp (C*b)⌋₊

theorem length {η : ℝ} {b w : ℕ} (he : 0 < η) (he' : η ≤ 1/20)
    (hb : 20 ≤ η*b) (hw : w < guard η b / 2 + 1) :
    η*b ≤ 4 * (↑(guard η b - w) : ℝ) := by
  have hL : (b : ℝ) ≤ 5 * (↑((b+3)/5 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show b ≤ 5 * ((b+3)/5) + 2 by omega)
  have hg : 3 * η * (↑((b+3)/5 : ℕ) : ℝ) < (guard η b : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have ha : (guard η b : ℝ) ≤ 2 * (↑(guard η b - w) : ℝ) := by
    exact_mod_cast (show guard η b ≤ 2 * (guard η b - w) by omega)
  linarith [mul_le_mul_of_nonneg_left hL he.le]

/-- A sufficient constant at any fixed positive mixing parameter.
    The conclusion holds at every cut in the window. -/
theorem constant {η C : ℝ} {b w A : ℕ} (hC : 0 ≤ C)
    (he : 0 < η) (he' : η ≤ 1/20)
    (hb : 20 ≤ η*b) (hw : w < guard η b / 2 + 1)
    (hA : Real.exp (4*C/η) ≤ A) :
    height C b ≤ A^(guard η b - w) := by
  let a := guard η b - w
  have ha : η*b ≤ 4*(a : ℝ) := length he he' hb hw
  have h : C*b ≤ a*(4*C/η) := by
    rw [← mul_div_assoc, le_div_iff₀ he]
    linarith [mul_le_mul_of_nonneg_left ha hC]
  have hh : (↑(height C b) : ℝ) ≤ (A : ℝ)^a := by
    calc
      _ ≤ Real.exp (C*b) := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp (a*(4*C/η)) := Real.exp_le_exp_of_le h
      _ = Real.exp (4*C/η)^a := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hA _
  exact_mod_cast hh

theorem fortieth {A b a H : ℕ} (hu : H^40 ≤ b^a) (hA : b ≤ A^40) : H ≤ A^a := by
  have hs : H^40 ≤ (A^a)^40 := by
    rw [← pow_mul, Nat.mul_comm a, pow_mul]
    exact hu.trans (Nat.pow_le_pow_left hA a)
  exact (Nat.pow_le_pow_iff_left (by decide : 40 ≠ 0)).mp hs

end Lumen.LinearGuard
