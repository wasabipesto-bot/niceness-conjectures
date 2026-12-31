import SSFormula

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Spectrum
open Finset Real Lumen.Fejer Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {q D : ℕ} {n : ℤ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

/-- The mean output weight of a fixed input node is exactly 1/q². -/
theorem column (hd : 0 < D) (q : ℕ) {r : ℕ} (hr : 2*D < r) (j : ℕ × ℕ) :
    (∑ u ∈ nodes r, tensor q D (point r u) j) / (r:ℝ)^2 = 1/(q:ℝ)^2 := by
  let a (k : ℤ × ℤ) := (multiplier D k:ℂ) * conj (character k (point q j)) / (q:ℂ)^2
  have he (z : ℝ × ℝ) : (tensor q D z j:ℂ) = poly D a z := by
    rw [tensor_expand,poly,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    unfold a
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp_rw [he]
  exact (exact_mean hr a).trans (by simp [a,multiplier_dc hd,char_zero])

theorem averaged_square (hd : 0 < D) (hq : D ≤ q) (z : ℝ × ℝ) (f : ℝ × ℝ → ℂ) :
    ‖smooth q D f z‖^2 ≤ ∑ j ∈ nodes q, tensor q D z j * ‖f (point q j)‖^2 :=
  weighted_cs (nodes q) (tensor q D z) (fun j => f (point q j))
    (positive q D z) (mass hd hq z)

/-- Contraction from sampled input energy to output Fourier energy,
including the range D ≤ q ≤ 2D where input frequencies may alias. -/
theorem energy (hd : 0 < D) (hq : D ≤ q) (f : ℝ × ℝ → ℂ) :
    ∑ k ∈ box (D+1), ‖coeff q D f k‖^2 ≤
      (∑ j ∈ nodes q, ‖f (point q j)‖^2) / (q:ℝ)^2 := by
  let r := 2*D+1
  have hr : 2*D < r := Nat.lt_succ_self _
  have hp : 0 < r := Nat.succ_pos _
  calc
    _ = (∑ u ∈ nodes r, ‖smooth q D f (point r u)‖^2) / (r:ℝ)^2 := by
      rw [as_poly,parseval hr,mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (∑ u ∈ nodes r, ∑ j ∈ nodes q, tensor q D (point r u) j *
        ‖f (point q j)‖^2) / (r:ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun _ _ => averaged_square hd hq _ f)
        (sq_nonneg _)
    _ = _ := by
      rw [sum_comm,div_eq_mul_inv,div_eq_mul_inv,sum_mul,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      have h := column hd q hr j
      rw [one_div,div_eq_mul_inv] at h
      rw [← sum_mul,← h]
      ring

theorem energy_four (hd : 0 < D) (hq : D ≤ q) (hf : Small f) :
    ∑ k ∈ box (D+1), ‖coeff q D f k‖^2 ≤ 4 := by
  have hp := hd.trans_le hq
  refine (energy hd hq f).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ ∑ _j ∈ nodes q, (2:ℝ)^2 :=
      sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hf _) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,nodes,card_product,card_range,Nat.cast_mul]
      ring

end Lumen.Spectrum
end
