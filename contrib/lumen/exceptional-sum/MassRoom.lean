import SumLoss

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tail
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Lumen.Adjacent (exceptional originalMass rootPath)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

theorem density_ok (h : 8*s ≤ p*R) (hj : j ≤ s) :
    3/4 ≤ Adjacent.density p R j := by
  have hp := NeZero.pos p
  have hr := NeZero.pos R
  have hx : (8:ℝ)*j ≤ (p:ℝ)*R := by
    exact_mod_cast (show 8*j ≤ p*R by omega)
  have he : (2:ℝ)*j/(p*R) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p*R)]
    linarith
  unfold Adjacent.density
  linarith only [he]

omit [NeZero p] in
theorem inputs {H L : ℕ} (hp : p.Prime) (hn : n+1 ≤ L)
    (hH : 1 ≤ H) (hL : 46 ≤ L) (h : Ready p H L) (hd : Depth p d) :
    5 ≤ p ∧ 20*(n+1) ≤ p ∧ (100:ℕ)^(2000*H) ≤ p^3 := by
  have hl := (Family.room hL h hd).1
  have hb : 20*(n+1) ≤ p := by
    have h₁ := Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    have h₂ : (1:ℝ) ≤ H := by exact_mod_cast hH
    have h₃ : (n:ℝ)+1 ≤ L := by exact_mod_cast hn
    unfold Ready at h
    have hw : (20:ℝ)*(n+1) ≤ p := by
      linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) L)]
    exact_mod_cast hw
  have hc : (100:ℝ) ≤ exp 100 := by linarith [Real.add_one_le_exp 100]
  have hx : (100:ℝ)^(2000*H) ≤ (p:ℝ)^3 := by
    have hp' := hp.pos
    refine (pow_le_pow_left₀ (by norm_num) hc _).trans ?_
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    push_cast
    linarith
  refine ⟨by omega,by omega,?_⟩
  exact_mod_cast hx

omit [NeZero p] in
theorem ample {a : ℕ} (h : Ready p (a+1) ((a+1)*(block a+46))) (hd : Depth p d) :
    (a+3)*(1000*(a+1)) ≤ d ∧ block a+1 ≤ d := by
  have big := (Family.room (by nlinarith : 46 ≤ (a+1)*(block a+46)) h hd).2
  have hL : a ≤ block a := by unfold block; omega
  have h₁ : a+3 ≤ (a+1)*(block a+46) := by nlinarith
  exact ⟨by nlinarith [Nat.mul_le_mul_left (a+1) h₁],by nlinarith⟩

end Lumen.Tail
end
