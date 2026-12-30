import EarlyDeviation

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

theorem factor_upper {k b : ℕ} (hd : 4*d ≤ p) (hb : p-1 ≤ b) (hk : k < 2*d) :
    factor p b k ≤ exp (4*d/(p:ℝ)) := by
  unfold factor
  split
  · have hp := NeZero.pos p
    have h₁ : (p:ℝ) ≤ ↑(b-k) + 2*(d:ℝ) := by
      exact_mod_cast (show p ≤ (b-k)+2*d by omega)
    have h₂ : (p:ℝ) ≤ 2*↑(b-k) := by
      exact_mod_cast (show p ≤ 2*(b-k) by omega)
    have hx : 0 < (↑(b-k):ℝ) := by exact_mod_cast (show 0 < b-k by omega)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hx, add_mul,one_mul,div_mul_eq_mul_div]
    have he : (2:ℝ)*d ≤ 4*d*↑(b-k)/(p:ℝ) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < p)]
      linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) d)]
    linarith
  · exact (Real.exp_pos _).le

theorem odds_upper (x : Path p R) (hd : 4*d ≤ p) (hj : j < 2*d) :
    odds x j (x j) ≤ exp (4*d/(p:ℝ)) := by
  have hu (c : Fin R) : used x j c ≤ j := by
    simpa [used] using sum_le_sum (s:=range j) (fun k _ =>
      show (if Bins.offset p R (x k) = c then 1 else (0:ℕ)) ≤ 1 by split <;> omega)
  unfold odds
  dsimp only
  split
  · exact factor_upper hd (by unfold Bins.available; split <;> omega) ((hu _).trans_lt hj)
  · exact (Real.exp_pos _).le

theorem weight_growth (x : Path p R) (hd : 4*d ≤ p) (hj : j ≤ 2*d) :
    mass x j ≤ exp (4*d/(p:ℝ))^j := by
  induction j with
  | zero => simp [mass,legal,used,Bins.weight]
  | succ j ih =>
    rw [next_mass,pow_succ]
    have h : 0 ≤ odds x j (x j) := by
      unfold odds
      dsimp only
      split
      · unfold factor
        split <;> positivity
      · exact le_rfl
    exact mul_le_mul (ih (by omega)) (odds_upper x hd hj) h (by positivity)

theorem early_mass (x : Path p R) (hd : 4*d ≤ p) (hi : i ≤ d) :
    mass x (2*i) ≤ exp (8*(d:ℝ)^2/p) := by
  have h : 2*i ≤ 2*d := by omega
  refine (weight_growth x hd h).trans ?_
  refine (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) h).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Lumen.Initial
end
