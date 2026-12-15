import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace Lumen.Lines
open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

private theorem pullback (w : G → ℝ) (hw : ∀ v, 0 ≤ w v) (sw : ∑ v, w v ≤ 1)
    (f : G → G) (c : ℕ) (h : ∀ v, (univ.filter fun z => f z = v).card ≤ c) :
    ∑ z, w (f z) ≤ (c : ℝ) := by
  rw [← sum_fiberwise univ f (fun z => w (f z))]
  calc
    _ ≤ ∑ v, (c : ℝ) * w v := by
      refine sum_le_sum fun v _ => ?_
      have e : ∑ z ∈ univ.filter (fun z => f z = v), w (f z) =
          ∑ _z ∈ univ.filter (fun z => f z = v), w v :=
        sum_congr rfl fun z hz => congrArg w (mem_filter.mp hz).2
      rw [e, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h v)) (hw v)
    _ ≤ (c : ℝ) := by
      rw [← mul_sum]
      simpa using mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg (α := ℝ) c)

/-- The scalar estimate after Parseval in (9). w is squared Fourier
    mass, t = ε² and o is the trivial frequency. The two frequency
    maps need not be permutations, including in even bases. -/
theorem centered (w : G → ℝ) (hw : ∀ v, 0 ≤ w v) (sw : ∑ v, w v ≤ 1)
    (o : G) {t : ℝ} (ht : 0 ≤ t) (hsmall : ∀ v, v ≠ o → w v ≤ t)
    (f g : G → G) (hf : ∀ v, (univ.filter fun z => f z = v).card ≤ 3)
    (hg : ∀ v, (univ.filter fun z => g z = v).card ≤ 2) :
    (∑ z, if f z = o ∧ g z = o then 0 else w (f z)*w (g z)) ≤ 5*t := by
  have sf : ∑ z, w (f z) ≤ 3 := by simpa using pullback w hw sw f 3 hf
  have sg : ∑ z, w (g z) ≤ 2 := by simpa using pullback w hw sw g 2 hg
  calc
    _ ≤ ∑ z, (w (f z) + w (g z))*t := by
      refine sum_le_sum fun z _ => ?_
      split
      · exact mul_nonneg (add_nonneg (hw _) (hw _)) ht
      · rename_i h
        rw [add_mul]
        by_cases h1 : f z = o
        · exact (mul_le_mul_of_nonneg_left (hsmall _ (fun h2 => h ⟨h1, h2⟩)) (hw _)).trans
            (le_add_of_nonneg_right (mul_nonneg (hw _) ht))
        · rw [mul_comm (w (f z)) (w (g z))]
          exact (mul_le_mul_of_nonneg_left (hsmall _ h1) (hw _)).trans
            (le_add_of_nonneg_left (mul_nonneg (hw _) ht))
    _ ≤ 5*t := by
      rw [← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (by linarith) ht

#print axioms centered
end Lumen.Lines
