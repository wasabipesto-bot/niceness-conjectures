import AbsoluteDrift
import DrawStep

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Taylor
open Real (exp)
open Lumen.Law Lumen.Adjacent Lumen.Continue Lumen.Family Lumen.Moving
open Lumen.Energy (Words)
open Lumen.Tuple (av)
open scoped BigOperators Classical

variable {p R r m k n : ℕ} [NeZero p] [NeZero R]
variable {t B D M : ℝ}

/-- Keep the moving exponential on the left and use the frozen one on the right. -/
theorem local_error {a u : ℝ} (ha : |a| ≤ 1) (hu : |u| ≤ 1) :
    |exp a * (exp u - 1) - u| ≤ (4*|a| + |u|)*|u| := by
  calc
    _ = |(exp a - 1)*(exp u - 1) + (exp u - 1 - u)| := by ring_nf
    _ ≤ |(exp a - 1)*(exp u - 1)| + |exp u - 1 - u| := abs_add_le ..
    _ ≤ (2*|a|)*(2*|u|) + u^2 := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul (Real.abs_exp_sub_one_le ha) (Real.abs_exp_sub_one_le hu)
        (abs_nonneg _) (by positivity)) (Real.abs_exp_sub_one_sub_id_le hu)
    _ = _ := by rw [add_mul, ← sq |u|, sq_abs]; ring

def remainder (n : ℕ) (t B : ℝ) := (4*(n:ℝ)+1)*t^2*B

/-- a is the deviation at the last short depth, b the frozen deviation. -/
theorem scalar {a b u : ℝ} (hB : 0 ≤ B) (ha : |a-b| ≤ n*B) (hu : |u| ≤ B)
    (ht : (n+1:ℝ)*|t| * B ≤ 1) :
    |exp (t*a)*(exp (t*u)-1) - exp (t*b)*(t*u)| ≤
      exp (t*b) * (remainder n t B * |u|) := by
  have hx : |t*(a-b)| ≤ |t| * (n*B) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have hy : |t*u| ≤ |t| * B := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have ex := mul_nonneg (abs_nonneg t) hB
  have ey := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ex
  have h := local_error (hx.trans (by linarith)) (hy.trans (by linarith))
  have he : exp (t*a) = exp (t*b) * exp (t*(a-b)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he,mul_assoc,← mul_sub,abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine h.trans ((mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)) hy)
    (abs_nonneg _)).trans_eq ?_)
  rw [abs_mul, remainder, ← sq_abs t]
  ring

end Lumen.Taylor
end
