import MassBridge

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

/-- A simple lower bound on the coefficient already required for (8). -/
theorem geometric (n : ℕ) : 16*(n:ℝ)^2 ≤ (3:ℝ)^(2*(n+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    · have h : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      rw [Nat.cast_succ, mul_add 2 (n+1) 1, mul_one, pow_add]
      nlinarith

theorem coeff_lower (n : ℕ) : 640*(n:ℝ)^3 ≤ Taylor.coeff n 4 := by
  have hi : 0 ≤ Absolute.coarse n n := by unfold Absolute.coarse; positivity
  have hx : 0 ≤ Taylor.stepSize n 4 := by unfold Taylor.stepSize; positivity
  unfold Taylor.coeff
  apply le_add_of_le_of_nonneg _ (by positivity)
  unfold Absolute.constant
  apply le_max_of_le_right
  unfold Absolute.coarse
  linarith only [Nat.cast_nonneg (α:=ℝ) n,
    mul_le_mul_of_nonneg_right (geometric n) (Nat.cast_nonneg (α:=ℝ) n)]

omit [NeZero p] in
theorem ready {H L : ℕ} (hn : 10 ≤ n) (hL : H*L ≤ n*n*(n+46))
    (h : Taylor.coeff n 4 ≤ log p/100) : Ready p H L := by
  have hi : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (H:ℝ)*L ≤ n*(n:ℝ)*(n+46) := by exact_mod_cast hL
  unfold Ready
  linarith only [h,hl, coeff_lower n,
    mul_le_mul_of_nonneg_right hi (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]

theorem coeff_one (hn : 1 ≤ n) : 1 ≤ Taylor.coeff n 4 := by
  apply le_trans _ (step_le hn (by norm_num))
  unfold Taylor.stepSize
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem scale_input (hn : 1 ≤ n) (h : Taylor.coeff n 4 ≤ log p/100) :
    ((n+1:ℝ)*Taylor.stepSize n 4)^2 ≤ p := by
  have hp := NeZero.pos p
  have hx := (step_le hn (by norm_num)).trans h
  have h₁ : (n:ℝ)+1 ≤ Taylor.stepSize n 4 := by
    unfold Taylor.stepSize
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have h₂ : Taylor.stepSize n 4 ≤ exp (log p/4) := by
    linarith [Real.add_one_le_exp (log p/4),coeff_one hn]
  have he := mul_le_mul (h₁.trans h₂) h₂ (by unfold Taylor.stepSize; positivity)
    (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (by unfold Taylor.stepSize; positivity) he 2).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(log p/4 + log p/4) = log p by norm_num; ring,
    Real.exp_log (by positivity : (0:ℝ) < p)]

omit [NeZero R] in
theorem plain_data (hn : 1 ≤ n) (h : Taylor.coeff n 4 ≤ log p/100)
    (hs : 8*s ≤ p*R) (hs' : 0 < s) :
    Data (fun _ => Indexed.vacant p R) (s-1) n s 4 :=
  ⟨hs,by omega,le_rfl,fun _ => Indexed.vacant_ready _ _ (by norm_num),scale_input hn h⟩

end Lumen.Initial
end
