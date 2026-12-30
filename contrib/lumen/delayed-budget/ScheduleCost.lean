import AverageCharge

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

/-- Reduce 2E to 1/b by a sufficient threshold in integers. -/
theorem error {E : ℝ} (hN : 0 < N)
    (hs : (2*(p*R))^N ≤ p^i) (he : E^N ≤ 1/(p:ℝ)^i) :
    2*E ≤ 1/((p:ℝ)*R) := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have h : (2*((p:ℝ)*R))^N ≤ (p:ℝ)^i := by exact_mod_cast hs
  have he' : E^N ≤ (1/(2*((p:ℝ)*R)))^N := by
    rw [div_pow,one_pow]
    exact he.trans (one_div_le_one_div_of_le (by positivity) h)
  have hb : E ≤ 1/(2*((p:ℝ)*R)) := le_of_not_gt fun hgt =>
    he'.not_gt (pow_lt_pow_left₀ hgt (by positivity) hN.ne')
  rw [le_div_iff₀ (by positivity : (0:ℝ) < p*R)]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*(p*R))] at hb
  linarith

omit [NeZero p] [NeZero R] in
theorem enough {A : ℕ} (hp : 2 ≤ p) (hr : R ≤ p^A) (hi : (A+2)*N ≤ i) :
    (2*(p*R))^N ≤ p^i := by
  refine le_trans (Nat.pow_le_pow_left ?_ N)
    ((pow_mul p (A+2) N).ge.trans (Nat.pow_le_pow_right (by omega) hi))
  rw [pow_succ',pow_succ']
  exact Nat.mul_le_mul hp (Nat.mul_le_mul_left p hr)

def temp (p R s : ℕ) (K : ℝ) (i : ℕ) := temperature p (p*R) s i K
def ratio (p R : ℕ) (K : ℝ) := K / ((p:ℝ)*R)
def rate (p R n s : ℕ) (K : ℝ) := ratio p R K * (logSlots p R n s + 2)

omit [NeZero p] [NeZero R] in
theorem ratio_nn (p R : ℕ) (hK : 0 ≤ K) : 0 ≤ ratio p R K := by
  unfold ratio
  positivity

omit [NeZero p] [NeZero R] in
theorem temp_nn (p R s i : ℕ) (hK : 0 ≤ K) : 0 ≤ temp p R s K i := by
  unfold temp temperature
  positivity

omit [NeZero p] [NeZero R] in
theorem cooling (p R s : ℕ) (hK : 0 ≤ K) (h : i ≤ j) :
    temp p R s K j ≤ temp p R s K i := by
  unfold temp temperature
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)

omit [NeZero p] [NeZero R] in
theorem next (p R : ℕ) (K : ℝ) (h : j < s) :
    temp p R s K j = (1+ratio p R K) * temp p R s K (j+1) := by
  unfold temp temperature ratio
  rw [Nat.cast_mul, show s-j = s-(j+1)+1 by omega, pow_succ]
  ring

theorem covers (p R n s : ℕ) [NeZero R] (hK : 1 ≤ K) :
    1/((p:ℝ)*R) ≤ rate p R n s K := by
  have h := log_nonneg p R n s
  have hK' : 0 ≤ K := by linarith
  exact (div_le_div_of_nonneg_right hK (by positivity : (0:ℝ) ≤ p*R)).trans
    (le_mul_of_one_le_right (ratio_nn p R hK') (by linarith))

end Lumen.Delayed
end
