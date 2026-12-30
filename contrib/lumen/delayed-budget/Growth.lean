import RecordsBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

/-- Keep the saving from 8s ≤ b when bounding the exponent. -/
theorem exponent {a : ℕ} (hp : 5 ≤ p) (hR : R ≤ p^a) (hs : 8*s ≤ p*R)
    (hm : m ≤ s) (hk : 0 ≤ K) :
    (m:ℝ)*rate p R n s K ≤ K/8 * (↑((a+1)*(n+46)) * log p + 2) := by
  have hp₀ := NeZero.pos p
  have hr₀ := NeZero.pos R
  have hx : (8:ℝ)*m ≤ (p:ℝ)*R := by
    exact_mod_cast (show 8*m ≤ p*R by omega)
  have hy : (m:ℝ)*ratio p R K ≤ K/8 := by
    unfold ratio
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < p*R)]
    linarith only [mul_le_mul_of_nonneg_right hx hk]
  rw [rate,← mul_assoc]
  exact mul_le_mul hy (add_le_add (log_bound hp hR (by omega)) le_rfl)
    (add_nonneg (log_nonneg p R n s) (by norm_num)) (by positivity)

end Lumen.Delayed
end
