import STRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousTime
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ}

theorem cell_error (g : Grid M R N w) (ξ : ℝ) (j : ℕ) :
    |weight ξ N w j - 4*w| ≤ 16/N := by
  have hn := g.hn
  have hw := g.hw
  have hM : 0 < M := Nat.pos_of_ne_zero (by intro h; have hm := g.hm; simp [h] at hm)
  have hw1 : 4*w ≤ 1 := by
    linarith only [g.hm,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ M by exact_mod_cast hM) hw.le]
  let n : ℝ := #(window ξ N (1/2) (1/4))
  let m : ℝ := #(window ξ N (start w j) w)
  have hl : N/8 ≤ n := full_count hn hw g.hm g.hnw ξ
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hl
  have h1 : |m-N*w| < 1 := window_card hn hw ξ _
  have h2 : |n-N*(1/4)| < 1 := window_card hn (by norm_num) ξ _
  have e : |m-4*w*n| ≤ 2 := by
    rw [show m-4*w*n = m-N*w - 4*w*(n-N*(1/4)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*w)]
    linarith only [h1,hw1,mul_le_mul_of_nonneg_left h2.le (by positivity : 0 ≤ 4*w)]
  change |m/n - 4*w| ≤ _
  rw [div_sub' hp.ne',mul_comm n (4*w),abs_div,abs_of_pos hp,div_le_div_iff₀ hp hn]
  linarith only [hl,mul_le_mul_of_nonneg_right e hn.le]

theorem weight_error (g : Grid M R N w) (ξ : ℝ) :
    ∑ j ∈ range M, |weight ξ N w j - 4*w| ≤ 4/(N*w) := by
  have hn := g.hn
  have hw := g.hw
  refine (sum_le_sum (s:=range M) (fun j _ => cell_error g ξ j)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  linarith only [g.hm]

theorem replace_weights (g : Grid M R N w) (ξ : ℝ) (v : ℕ → ℝ)
    (hv : ∀ j ∈ range M, |v j| ≤ 4) :
    |(∑ j ∈ range M, weight ξ N w j * v j) - ∑ j ∈ range M, 4*w*v j| ≤
      16/(N*w) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range M, |weight ξ N w j - 4*w| * 4 := by
      apply sum_le_sum
      intro j hj
      rw [← sub_mul,abs_mul]
      gcongr
      exact hv j hj
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (weight_error g ξ) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Lumen.ContinuousTime
end
