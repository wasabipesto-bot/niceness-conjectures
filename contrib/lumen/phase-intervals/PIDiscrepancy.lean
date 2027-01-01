import PIUpper

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}

theorem one_side (hd : 0 < D) (hl : 0 ≤ l) (hr : 0 < ρ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (x : ℕ → ℝ) (a : ℝ) :
    hits S w x a l - l * (∑ i ∈ S, w i) ≤
      loss D ρ * (∑ i ∈ S, w i) + remainder D S w x := by
  unfold loss
  linarith only [accumulate hd hr hw x a l,node_total hd hl hr hw x (-a+ρ)]

/-- Simultaneous control with an interval-independent right side. -/
theorem discrepancy (hd : 0 < D) (hr : 0 < ρ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (x : ℕ → ℝ) (a : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1) :
    |hits S w x a l - l * (∑ i ∈ S, w i)| ≤
      loss D ρ * (∑ i ∈ S, w i) + remainder D S w x := by
  have he : (∑ i ∈ S, w i) - hits S w x a l ≤ hits S w x (a+l) (1-l) := by
    rw [hits,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    simpa only [mul_sub,mul_one] using
      mul_le_mul_of_nonneg_left (complement_le hl a (x i)) (hw i hi)
  refine abs_le.mpr ⟨?_,one_side hd hl hr hw x a⟩
  linarith only [he,one_side hd (sub_nonneg.mpr hu) hr hw x (a+l)]

theorem mode_count (D : ℕ) : #(modes D) = 2*D := by
  rw [modes,card_erase_of_mem (zero_line D),line,Int.card_Icc]
  omega

theorem mode_bound {k : ℤ} (hk : k ∈ modes D) : 1 ≤ |(k:ℝ)| ∧ |(k:ℝ)| ≤ D := by
  rw [modes,mem_erase,line,mem_Icc] at hk
  have he : (1:ℤ) ≤ |k| ∧ |k| ≤ D := by rw [abs_eq_max_neg]; omega
  exact_mod_cast he

theorem loss_scale {T : ℕ} (ht : 0 < T) :
    loss (T^2) (1/T) ≤ 11/(T:ℝ) := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast ht
  have he : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  rw [loss,Nat.cast_pow]
  field_simp
  linarith only [he]

end Lumen.PhaseIntervals
end
