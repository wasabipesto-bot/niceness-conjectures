import Slack

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical

variable {b s i p : ℕ} {K : ℝ}

def density (b j : ℕ) := 1 - (2:ℝ)*j/b

theorem density_ok (h : 2*i ≤ b) : density b i ∈ Set.Icc (0:ℝ) 1 := by
  unfold density
  by_cases hb : b = 0
  · simp [hb]
  have hi : (2:ℝ)*i ≤ b := by exact_mod_cast h
  have hv : (2:ℝ)*i/b ≤ 1 := (div_le_one (by positivity)).mpr hi
  exact ⟨sub_nonneg.mpr hv, sub_le_self _ (by positivity)⟩

theorem ordinary (h : 2*i ≤ b) (n : ℕ) : |density b i ^ n| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := density_ok h
  rw [abs_of_nonneg (pow_nonneg h₁ n)]
  exact pow_le_one₀ h₁ h₂

theorem centered {w : ℝ} (h : 2*i ≤ b) (hw : 0 ≤ w) (hw' : w ≤ 1)
    {n : ℕ} (due : Fin n → ℕ) :
    |w * ∏ q, density b (min i (due q))| ≤ 1 := by
  have he (q : Fin n) := density_ok (b:=b) (i:=min i (due q)) (by omega)
  rw [abs_of_nonneg (mul_nonneg hw (prod_nonneg fun q _ => (he q).1))]
  refine (mul_le_mul_of_nonneg_right hw' (prod_nonneg fun q _ => (he q).1)).trans ?_
  rw [one_mul]
  exact prod_le_one₀ (fun q _ => (he q).1) (fun q _ => (he q).2)

/-- The schedule t_i in C4.36 §6.1, writing p^(1/4) via log. -/
def temperature (p b s i : ℕ) (K : ℝ) :=
  Real.exp (Real.log p/4) * (1 + K/b)^(s-i)

theorem control {t : ℝ} (hi : Depth p i)
    (hp : 1 ≤ p) (ht : |t| ≤ Real.exp (26 * Real.log p / 100)) :
    |t| ≤ i := by
  have h := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)
  exact ht.trans ((Real.exp_le_exp.mpr (by linarith : 26 * Real.log p / 100 ≤
    2 * Real.log p / 5)).trans hi)

theorem schedule_ok {j : ℕ} (hb : 0 < b) (hs : s ≤ b)
    (hk : 0 ≤ K) (hk' : K ≤ Real.log p / 100) :
    |temperature p b s j K| ≤ Real.exp (26 * Real.log p / 100) := by
  unfold temperature
  rw [abs_of_nonneg (by positivity)]
  have he : 1 + K/b ≤ Real.exp (K/b) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he (s-j))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have ht : ((s-j:ℕ):ℝ) ≤ b := by exact_mod_cast (Nat.sub_le s j).trans hs
  have hv := mul_le_mul_of_nonneg_right ht (show 0 ≤ K / b by positivity)
  rw [mul_div_cancel₀ K (by positivity : (b:ℝ) ≠ 0)] at hv
  linarith

end Lumen.Family
end
