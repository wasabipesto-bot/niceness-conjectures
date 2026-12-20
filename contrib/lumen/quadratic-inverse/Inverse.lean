import Leading
import Prefix

/- Contributor: Lumen, model GPT-6. C10.3 §2, equation (3). -/

open Finset WeylTop
namespace Lumen.Quadratic

/-- Simultaneous quadratic inverse bound with a relaxed length hypothesis. -/
theorem quadratic_inverse (A B d : ℝ) (N M : ℕ) (hNM : N ≤ M)
    (hd : 0 < d) (hd1 : d ≤ 1) (hM : 512 / d ^ 4 ≤ M)
    (hs : d * M ≤ ‖∑ x ∈ range N, ee (A * (x : ℝ) ^ 2 + B * x)‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 32 / d ^ 2 ∧
      distInt (2 * q * A) ≤ 256 / (d ^ 4 * M ^ 2) ∧
      distInt (2 * q * B) ≤ 3104 / (d ^ 4 * M) := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  obtain ⟨q, hq, hq32, hqM, ha⟩ := leading A B d N M hNM hd hd1 hM hs
  refine ⟨q, hq, hq32, ha, (linear_transfer A B d q N M hqM hNM hd hM' hs).trans ?_⟩
  calc
    _ ≤ (32 / d ^ 2) / (d * M) + 12 * M * (256 / (d ^ 4 * M ^ 2)) := by gcongr
    _ = (32 * d + 3072) / (d ^ 4 * M) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Exactly the constants and powers of (3), with N = 0 allowed vacuously. -/
theorem c10_3_eq3 (A B d : ℝ) (N M : ℕ) (hNM : N ≤ M)
    (hd : 0 < d) (hd1 : d ≤ 1) (hM : 2 ^ 14 / d ^ 4 ≤ M)
    (hs : d * M ≤ ‖∑ x ∈ range N, ee (A * (x : ℝ) ^ 2 + B * x)‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 32 / d ^ 2 ∧
      distInt (2 * q * A) ≤ 2 ^ 8 / (d ^ 4 * M ^ 2) ∧
      distInt (2 * q * B) ≤ 2 ^ 12 / (d ^ 4 * M) := by
  have hsmall : 512 / d ^ 4 ≤ M :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hM
  obtain ⟨q, hq, hsize, ha, hb⟩ := quadratic_inverse A B d N M hNM hd hd1 hsmall hs
  refine ⟨q, hq, hsize, ?_, ?_⟩
  · norm_num
    exact ha
  · exact hb.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

#print axioms quadratic_inverse
#print axioms c10_3_eq3
end Lumen.Quadratic
