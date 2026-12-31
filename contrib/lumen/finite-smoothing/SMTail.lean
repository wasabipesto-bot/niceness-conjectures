import SMDominate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

theorem tail_units (hd : 0 < D) (hq : D ≤ q) (hr : 0 < ρ)
    (hh : 1 ≤ H*ρ) (hl : H ≤ q) (x : ℝ) :
    ∑ j ∈ outside q x ρ, weight q D x j ≤ 4*H/D := by
  have hH : 0 < (H:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hh) hr.le
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (hd.trans_le hq)
  have h := raw_tail hr hh hl D x
  unfold weight kernel
  simp only [div_eq_mul_inv] at h ⊢
  rw [← sum_mul,← sum_mul,mul_inv_le_iff₀ hq',mul_inv_le_iff₀ hD]
  apply le_of_mul_le_mul_right _ hH
  exact h.trans_eq (by field_simp)

theorem tail_one (hd : 0 < D) (hq : D ≤ q) (x ρ : ℝ) :
    ∑ j ∈ outside q x ρ, weight q D x j ≤ 1 := by
  refine le_trans ?_ (mass_one hd hq x).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => nonnegative _ _ _ _)

theorem tail (hd : 0 < D) (hq : D ≤ q) (hr : 0 < ρ) (x : ℝ) :
    ∑ j ∈ outside q x ρ, weight q D x j ≤ 8/(D*ρ) := by
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  by_cases h : 1 ≤ D*ρ
  · by_cases hρ : ρ ≤ 1
    · let H := ⌈1/ρ⌉₊
      have hu : H ≤ D := Nat.ceil_le.mpr ((div_le_iff₀ hr).mpr h)
      have hl : 1 ≤ H*ρ := (div_le_iff₀ hr).mp (Nat.le_ceil _)
      refine (tail_units hd hq hr hl (hu.trans hq) x).trans ?_
      have he : (H:ℝ) < 1/ρ+1 := Nat.ceil_lt_add_one (by positivity)
      have hk : (H:ℝ)*ρ ≤ 2 := by
        have ha := mul_lt_mul_of_pos_right he hr
        rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at ha
        linarith only [ha,hρ]
      field_simp
      linarith only [hk]
    · have h0 : outside q x ρ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hx := interior (mem_filter.mp hj).2
        linarith only [hx.1,hx.2,hρ]
      rw [h0,sum_empty]
      positivity
  · exact (tail_one hd hq x ρ).trans ((le_div_iff₀ (by positivity)).mpr (by linarith only [h]))

end Lumen.Smoothing
end
