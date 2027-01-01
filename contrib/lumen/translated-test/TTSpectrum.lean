import TTModes

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translated
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing Lumen.DigitCenter Lumen.Saving
open scoped BigOperators Classical
variable {b i d D M H : ℕ} {c γ N ξ X G R K β : ℝ} {k : ℤ × ℤ}

variable {A : (ℤ × ℤ) → ℂ}

theorem split_sum (S U : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ) {L B : ℝ}
    (hB : 0 ≤ B) (hs : (∑ k ∈ S, ‖A k‖^2) ≤ 1)
    (hu : (∑ k ∈ U, ‖A k‖^2) ≤ L)
    (hl : ∀ k, f k ≤ 1) (hh : ∀ k ∈ S, k ∉ U → f k ≤ B) :
    (∑ k ∈ S, ‖A k‖^2 * f k) ≤ L+B := by
  rw [← sum_filter_add_sum_filter_not S (fun k => k ∈ U)]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ k ∈ S.filter (· ∈ U), ‖A k‖^2 :=
        sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (hl k)
      _ ≤ ∑ k ∈ U, ‖A k‖^2 := sum_le_sum_of_subset_of_nonneg
        (fun _ hk => (mem_filter.mp hk).2) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hu
  · calc
      _ ≤ ∑ k ∈ S.filter (· ∉ U), ‖A k‖^2 * B :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (hh k (mem_filter.mp hk).1 (mem_filter.mp hk).2) (sq_nonneg _)
      _ ≤ (∑ k ∈ S, ‖A k‖^2)*B := by
        rw [sum_mul]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => mul_nonneg (sq_nonneg _) hB)
      _ ≤ _ := mul_le_of_le_one_left hB hs

theorem weighted (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : (∑ k ∈ box (cutoff b i c γ+1), ‖A k‖^2) ≤ 1)
    (hu : (∑ k ∈ box (radius b (splitIndex c i)+1), ‖A k‖^2) ≤ 16*π^2*(b:ℝ)^(-10*γ*i))
    (ξ : ℝ) :
    let G := (b:ℝ)^(γ*i)
    let β := level b i c / N
    Sampled.spectrum (cutoff b i c γ) (steps G β) N ξ β A ≤
      (16*π^2+833)*(b:ℝ)^(-3*γ*i) := by
  have hH := (step_size (record_params hb hc hγ hgap hi hid hN)).1
  have h := split_sum _ _ _ (by positivity : 0 ≤ 833*(((b:ℝ)^(γ*i))^3)⁻¹) hs hu
    (Sampled.response_le hH N ξ (level b i c / N))
    (fun _ hk hl => high_mode hb hc hγ hgap hi hid hN hk hl ξ)
  refine h.trans ?_
  have hp : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have hl : (b:ℝ)^(-10*γ*i) ≤ (b:ℝ)^(-3*γ*i) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
      (by linarith only [mul_nonneg hγ.le (Nat.cast_nonneg i)])
  rw [← rpow_mul_natCast hp,← rpow_neg hp,
    show -(γ*(i:ℝ)*↑(3:ℕ)) = -3*γ*i by push_cast; ring,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity)) le_rfl

end Lumen.Translated
end
