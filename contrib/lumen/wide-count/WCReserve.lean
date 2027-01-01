import UTRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WideCount
open Finset Real Lumen.UniformTransfer Lumen.Endpoint Lumen.CleanStep
open scoped Classical
variable {b n i k d T s : ℕ} {N ξ c γ M δ : ℝ} {Z : Finset ℕ}

/-- Exact last factor condition at positive depth, including the rounding slack. -/
def room (b n d : ℕ) := b+4*d ≤ 2*n+2

theorem sufficient (hn : 7*b ≤ 10*n) (hd : d ≤ b/10) : room b n d := by
  unfold room
  omega

theorem shrink (hr : room b n d) (hi : i ≤ d) : room b n i := by
  unfold room at *
  omega

theorem reserve (hr : room b n d) (hk : k ≤ 2*d) :
    b^k ≤ 2^k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : b ≤ 2*(n-k) := by unfold room at hr; omega
    rw [Nat.descFactorial_succ,pow_succ,pow_succ]
    exact (Nat.mul_le_mul (ih (by omega)) hf).trans_eq (by ring)

theorem mass (hb : 2 ≤ b) (hr : room b n d) :
    1/(4:ℝ)^d ≤ normalizer b n d := by
  have hp : 0 < b := by omega
  have hv : (b:ℝ)^(2*d) ≤ (2:ℝ)^(2*d)*n.descFactorial (2*d) := by
    exact_mod_cast reserve hr le_rfl
  rw [normalizer,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm (n.descFactorial (2*d):ℝ)]
  rwa [pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num] at hv

theorem positive (hb : 2 ≤ b) (hr : room b n d) : 0 < normalizer b n d :=
  lt_of_lt_of_le (by positivity) (mass hb hr)

/-- Divide the real-valued recurrence by its actual mass at each depth. -/
theorem normalize_step {x y : ℝ} (hb : 2 ≤ b) (hr : room b n i) (hi : 0 < i)
    (h : |x - factor b n (i-1) * y| ≤ M * (4^i * Redraw.cost b i γ)) :
    |x / normalizer b n i - y / normalizer b n (i-1)| ≤ M * (C * ratio b γ ^ i) := by
  have hp := positive hb hr
  have hp' := positive hb (shrink hr (show i-1 ≤ i by omega))
  have he := next_mass b n (i-1)
  rw [Nat.sub_add_cancel hi] at he
  have hy : y / normalizer b n (i-1) = (factor b n (i-1) * y) / normalizer b n i := by
    rw [div_eq_div_iff hp'.ne' hp.ne',he]
    ring
  rw [hy,← sub_div,abs_div,abs_of_pos hp,← cost_eq]
  refine (div_le_div_of_nonneg_right h hp.le).trans ?_
  refine (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) (by positivity) (mass hb hr)).trans_eq ?_
  rw [one_div,div_inv_eq_mul,mul_assoc M]

end Lumen.WideCount
end
