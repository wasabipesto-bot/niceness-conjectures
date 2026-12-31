import SMAway

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

theorem chord_sum (hr : 0 < ρ) (hf : Far ρ x) (hh : 1 ≤ H*ρ) :
    (H:ℝ) ≤ ∑ a ∈ range H, ‖wave (a*x)-1‖^2 := by
  have h := (Complex.re_le_norm (block H x)).trans (short_block hr hf hh)
  rw [block,Complex.re_sum] at h
  simp_rw [chord_sq]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  linarith only [h]

theorem swap_bound (D a : ℕ) (x : ℝ) :
    ‖block D x‖^2 * ‖wave (a*x)-1‖^2 ≤ 4*‖block a x‖^2 := by
  have he : ‖block D x‖ * ‖wave (a*x)-1‖ = ‖wave (D*x)-1‖ * ‖block a x‖ := by
    rw [chord a,chord D]
    ring
  have hu : ‖wave (D*x)-1‖ ≤ 2 := by
    rw [chord_norm]
    exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)
  rw [← mul_pow,he,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq
    (by norm_num : (2:ℝ)^2 = 4)) (sq_nonneg _)

/-- A sum of shorter blocks majorizes the tail with no logarithm. -/
theorem dominate (hr : 0 < ρ) (hf : Far ρ x) (hh : 1 ≤ H*ρ) (D : ℕ) :
    ‖block D x‖^2 * H ≤ ∑ a ∈ range H, 4*‖block a x‖^2 := by
  refine (mul_le_mul_of_nonneg_left (chord_sum hr hf hh) (sq_nonneg _)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun a _ => swap_bound D a x

def outside (q : ℕ) (x ρ : ℝ) :=
  (range q).filter fun (j : ℕ) => Far ρ (x-(j:ℝ)/q)

theorem raw_tail (hr : 0 < ρ) (hh : 1 ≤ H*ρ) (hq : H ≤ q) (D : ℕ) (x : ℝ) :
    (∑ j ∈ outside q x ρ, ‖block D (x-(j:ℝ)/q)‖^2) * H ≤ 4*(H:ℝ)^2*q := by
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ outside q x ρ, ∑ a ∈ range H, 4*‖block a (x-(j:ℝ)/q)‖^2 :=
      sum_le_sum fun j hj => dominate hr (mem_filter.mp hj).2 hh D
    _ ≤ ∑ j ∈ range q, ∑ a ∈ range H, 4*‖block a (x-(j:ℝ)/q)‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
    _ ≤ ∑ _a ∈ range H, 4*((H:ℝ)*q) := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      have he := (mem_range.mp ha).le
      rw [← mul_sum,block_sum (he.trans hq)]
      gcongr
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end Lumen.Smoothing
end
