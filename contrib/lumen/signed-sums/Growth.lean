import Records

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Family
open Finset Lumen.Bins
open scoped BigOperators Classical

variable {p A : ℕ} {M C X Y : ℝ}

/-- Convert a tenth-power bound into enough room for a sixth power. -/
theorem sixth {P : ℝ} (hy : 0 ≤ Y) (hx : 0 < X) (hp : 0 ≤ P)
    (ha : Y^10 ≤ M*X) (hb : P^5*M^3 ≤ X^2) : P*Y^6 ≤ X := by
  have he : (P*Y^6)^5 ≤ X^5 := by
    calc
      _ = P^5 * (Y^10)^3 := by ring
      _ ≤ P^5 * (M*X)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg hy 10) ha 3) (by positivity)
      _ = P^5*M^3*X^3 := by ring
      _ ≤ X^2*X^3 := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = X^5 := by ring
  exact le_of_not_gt fun h => (not_lt_of_ge he) (pow_lt_pow_left₀ h hx.le (by decide))

theorem block_size (a : ℕ) : ((block a : ℝ)+46) ≤ 64*((a:ℝ)+1)^3 := by
  unfold block
  push_cast
  nlinarith [sq_nonneg (a:ℝ), show 0 ≤ (a:ℝ)^3 by positivity]

/-- A finite threshold expressed in the two growth constants for A and K. -/
theorem sufficient {K : ℝ} (hc : 0 ≤ C)
    (hl : 0 < Real.log p) (hx : 0 < Real.log (Real.log p))
    (ha : ((A:ℝ)+1)^10 ≤ M*Real.log (Real.log p))
    (hb : (640100+4096*C)^5*M^3 ≤ Real.log (Real.log p)^2)
    (hk : K ≤ Real.exp (C*(block A:ℝ)^2)) :
    Ready p (A+1) ((A+1)*(block A+46)) ∧ K ≤ Real.log p / 100 := by
  let y := (A:ℝ)+1
  have hy : 1 ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have h0 : 0 ≤ y := by linarith
  have h6 : 1 ≤ y^6 := one_le_pow₀ hy
  have h5 : y^5 ≤ y^6 := pow_le_pow_right₀ hy (by decide)
  have he := sixth h0 hx (by positivity : (0:ℝ) ≤ 640100+4096*C) ha hb
  have hn : (block A:ℝ)+46 ≤ 64*y^3 := block_size A
  have hsum : 640000*y^6 + 100*y^6 + 4096*C*y^6 ≤ Real.log (Real.log p) := by
    linarith
  constructor
  · unfold Ready
    push_cast
    change 10000*y*(y*((block A:ℝ)+46)) ≤ Real.log p
    calc
      _ ≤ 10000*y*(y*(64*y^3)) := by gcongr
      _ = 640000*y^5 := by ring
      _ ≤ Real.log (Real.log p) := by linarith [show 0 ≤ C*y^6 by positivity]
      _ ≤ Real.log p := by
        have h := Real.add_one_le_exp (Real.log (Real.log p))
        rw [Real.exp_log hl] at h
        linarith
  · have hb2 : (block A:ℝ)^2 ≤ 4096*y^6 := by
      have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (block A))
        (by linarith : (block A:ℝ) ≤ 64*y^3) 2
      linarith
    have ht : C*(block A:ℝ)^2+100 ≤ Real.log (Real.log p) := by
      linarith [mul_le_mul_of_nonneg_left hb2 hc]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
    refine (mul_le_mul_of_nonneg_right hk (by norm_num : (0:ℝ) ≤ 100)).trans ?_
    have h100 : 100 ≤ Real.exp 100 := by linarith [Real.add_one_le_exp 100]
    refine (mul_le_mul_of_nonneg_left h100 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.le_log_iff_exp_le hl]
    exact ht

end Lumen.Family
end
