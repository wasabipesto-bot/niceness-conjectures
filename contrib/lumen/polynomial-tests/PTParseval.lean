import PTOrtho

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PolyTest
open Finset Real Lumen.NearVertex Lumen.Intervals
open Lumen.ShellEnergy Lumen.DyadicEnergy Lumen.Saving
open Lumen.KL (wave wave_add wave_int unit_wave phase)
open scoped BigOperators Classical ComplexConjugate
variable {q L M i b d : ℕ} {R N w ξ c γ : ℝ} {p k : ℤ × ℤ}

variable {a : ℤ × ℤ → ℂ}

def poly (L : ℕ) (a : ℤ × ℤ → ℂ) (z : ℝ × ℝ) :=
  ∑ k ∈ box (L+1), a k * character k z

def quadrature (q : ℕ) (f : ℝ × ℝ → ℂ) :=
  (∑ j ∈ nodes q, f (point q j)) / (q:ℂ)^2

theorem zero_in (L : ℕ) : (0,0) ∈ box (L+1) := by
  simp [mem_box,height]

theorem recover (hq : 2*L < q) (hk : k ∈ box (L+1)) (a : ℤ × ℤ → ℂ) :
    ∑ j ∈ nodes q, poly L a (point q j) * conj (character k (point q j)) =
      a k * (q:ℂ)^2 := by
  unfold poly
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ box (L+1), a p * (if p = k then (q:ℂ)^2 else 0) := by
      refine sum_congr rfl fun p hp => ?_
      rw [← mul_sum,ortho hq hp hk]
    _ = _ := by simp [mul_ite,hk]

theorem exact_mean (hq : 2*L < q) (a : ℤ × ℤ → ℂ) :
    quadrature q (poly L a) = a (0,0) := by
  have h := recover hq (zero_in L) a
  simp only [char_zero,map_one,mul_one] at h
  have hp : 0 < q := by omega
  rw [quadrature,h,mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne'))]

/-- The uniform Riemann sums on the unit square are eventually constant. -/
theorem mean_limit (L : ℕ) (a : ℤ × ℤ → ℂ) :
    Filter.Tendsto (fun q => quadrature q (poly L a)) Filter.atTop (nhds (a (0,0))) := by
  refine tendsto_const_nhds.congr' ?_
  exact (Filter.eventually_gt_atTop (2*L)).mono fun q hq => (exact_mean hq a).symm

theorem parseval (hq : 2*L < q) (a : ℤ × ℤ → ℂ) :
    ∑ j ∈ nodes q, ‖poly L a (point q j)‖^2 =
      (∑ k ∈ box (L+1), ‖a k‖^2) * (q:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  have h (j : ℕ × ℕ) :
      (↑(‖poly L a (point q j)‖^2):ℂ) =
        ∑ k ∈ box (L+1), conj (a k) *
          (poly L a (point q j) * conj (character k (point q j))) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    conv_lhs => rhs; rw [poly,map_sum]
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_mul]
    ring
  simp_rw [h]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum,recover hq hk,← mul_assoc,Complex.conj_mul',Complex.ofReal_pow]

theorem energy_le (ha : ∀ z, ‖poly L a z‖ ≤ 1) :
    ∑ k ∈ box (L+1), ‖a k‖^2 ≤ 1 := by
  let q := 2*L+1
  have hp : 0 < q := Nat.succ_pos _
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)^2 by positivity)
  rw [← parseval (show 2*L < q from Nat.lt_succ_self _) a,one_mul]
  calc
    _ ≤ ∑ _j ∈ nodes q, (1:ℝ)^2 :=
      sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ha _) _
    _ = _ := by simp [nodes,card_product,sq]

end Lumen.PolyTest
end
