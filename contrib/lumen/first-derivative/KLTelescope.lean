import KLCoefficient

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

variable {z : ℕ → ℂ} {u : ℕ → ℝ}

/-- Include both outside terms. There are n+2 points and n+1 increments. -/
theorem telescope (h : ∀ j ≤ n, coeff (u j) * z (j+1) = (coeff (u j)-1) * z j) :
    ∑ j ∈ range (n+2), z j =
    coeff (u 0)*z 0 + (∑ j ∈ range n, (coeff (u (j+1))-coeff (u j))*z (j+1)) -
      (coeff (u n)-1)*z (n+1) := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_one,sum_range_zero]
    linear_combination h 0 le_rfl
  | succ n ih =>
    rw [sum_range_succ, ih (fun j hj => h j (by omega)),sum_range_succ _ n]
    linear_combination h (n+1) le_rfl

theorem change_sum (hd : 0 < δ) (hu : ∀ j ≤ n, Inside δ (u j))
    (ho : (∀ j < n, u j ≤ u (j+1)) ∨ (∀ j < n, u (j+1) ≤ u j)) :
    ∑ j ∈ range n, ‖coeff (u (j+1)) - coeff (u j)‖ ≤ q δ := by
  have ht := q_range hd (hu 0 (Nat.zero_le n))
  have hb := q_range hd (hu n le_rfl)
  rcases ho with h | h
  · have he : ∑ j ∈ range n, ‖coeff (u (j+1)) - coeff (u j)‖ =
        ∑ j ∈ range n, (q (u j) - q (u (j+1)))/2 := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hm := anti hd (hu j hj'.le) (hu (j+1) hj') (h j hj')
      rw [distance,abs_of_nonpos (sub_nonpos.mpr hm),neg_sub]
    rw [he]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_range_sub' (fun j => q (u j))]
    linarith
  · have he : ∑ j ∈ range n, ‖coeff (u (j+1)) - coeff (u j)‖ =
        ∑ j ∈ range n, (q (u (j+1)) - q (u j))/2 := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hm := anti hd (hu (j+1) hj') (hu j hj'.le) (h j hj')
      rw [distance,abs_of_nonneg (sub_nonneg.mpr hm)]
    rw [he]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [sum_range_sub (fun j => q (u j))]
    linarith

theorem estimate (hd : 0 < δ) (hu : ∀ j ≤ n, Inside δ (u j))
    (ho : (∀ j < n, u j ≤ u (j+1)) ∨ (∀ j < n, u (j+1) ≤ u j))
    (hz : ∀ j, ‖z j‖ = 1)
    (h : ∀ j ≤ n, coeff (u j)*z (j+1) = (coeff (u j)-1)*z j) :
    ‖∑ j ∈ range (n+2), z j‖ ≤ bound δ := by
  have he : ‖∑ j ∈ range n, (coeff (u (j+1))-coeff (u j))*z (j+1)‖ ≤ q δ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,hz,mul_one]
    exact change_sum hd hu ho
  rw [telescope h]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul,norm_mul,hz,hz,mul_one,mul_one,(lengths hd (hu 0 (Nat.zero_le n))).1,
    (lengths hd (hu n le_rfl)).2,bound]
  linarith only [he,endpoints hd (hu 0 (Nat.zero_le n)),endpoints hd (hu n le_rfl)]

end Lumen.KL
end
