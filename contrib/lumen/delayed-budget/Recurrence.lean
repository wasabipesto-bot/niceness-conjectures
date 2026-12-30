import ScheduleCost

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Delayed
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average
open Lumen.Indexed (discrepancy)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

variable (Z : Tests p R n s) (v : ℕ → ℕ) (a₀ : ℕ) (K : ℝ)

/-- Use C4.36's special zero convention only for the recurrence. -/
def level (i : ℕ) (t : ℝ) :=
  if i = 0 then 0 else nu p R i (v i) a₀ (potential Z i t)

def A (i : ℕ) := level Z v a₀ i (temp p R s K i)

def B (i : ℕ) := A Z v a₀ K i - level Z v a₀ i (temp p R s K (i+1))

theorem level_nn (i : ℕ) (t : ℝ) : 0 ≤ level Z v a₀ i t := by
  unfold level
  split
  · exact le_rfl
  · exact nu_nonneg (fun x => pos Z i x t)

theorem B_nonneg (hK : 0 ≤ K) (i : ℕ) : 0 ≤ B Z v a₀ K i := by
  unfold B A level
  split
  · exact sub_nonneg.mpr le_rfl
  · exact sub_nonneg.mpr (nu_le fun x => monotone Z i x (temp_nn _ _ _ _ hK)
      (cooling _ _ _ hK (Nat.le_succ i)))

theorem B_le (i : ℕ) : B Z v a₀ K i ≤ A Z v a₀ K i :=
  sub_le_self _ (level_nn Z v a₀ _ _)

theorem pay (hK : 0 ≤ K) (hC : Taylor.coeff n M ≤ K) (hi : i < s)
    (hj : 0 < j) (hji : j ≤ i) :
    Taylor.coeff n M / ((p:ℝ)*R) * nu p R j (v j) a₀ (integrand Z j (temp p R s K (i+1))) ≤
      rate p R n s K * A Z v a₀ K j + B Z v a₀ K j := by
  have h := average Z j (v j) a₀ (temp_nn p R s (i+1) hK)
    (cooling p R s hK (Nat.succ_le_succ hji)) (ratio_nn p R hK)
    (div_le_div_of_nonneg_right hC (by positivity : (0:ℝ) ≤ p*R))
  rw [← next p R K (hji.trans_lt hi)] at h
  simpa only [rate,B,A,level,ite_eq_right hj.ne'] using h

/-- i+1 is the long depth and i-n the charged depth, with lag n+1. -/
theorem eight (hK : 1 ≤ K) (hC : Taylor.coeff n M ≤ K)
    (hN : 0 < N) (hp : (2*(p*R))^N ≤ p^i) (hn : n+1 ≤ i) (hi : i < s)
    (he : Step Z i (v (i+1)) (v i) (v (i-n)) a₀ N (temp p R s K (i+1)) M) :
    A Z v a₀ K (i+1) ≤ A Z v a₀ K i - B Z v a₀ K i + B Z v a₀ K (i-n) +
      rate p R n s K * (A Z v a₀ K (i-n) + 1) := by
  obtain ⟨E,_,hE,h⟩ := he
  have hx := (error hN hp hE).trans (covers p R n s hK)
  have hy := pay Z v a₀ K (zero_le_one.trans hK) hC hi (by omega : 0 < i-n) (Nat.sub_le i n)
  have hl : A Z v a₀ K (i+1) =
      nu p R (i+1) (v (i+1)) a₀ (potential Z (i+1) (temp p R s K (i+1))) := by
    simp [A,level]
  have hr : A Z v a₀ K i - B Z v a₀ K i =
      nu p R i (v i) a₀ (potential Z i (temp p R s K (i+1))) := by
    rw [B,sub_sub_cancel,level,ite_eq_right (by omega)]
  rw [hl,hr]
  linarith only [h,hx,hy]

end Lumen.Delayed
end
