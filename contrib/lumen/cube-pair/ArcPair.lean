import Block
import LemmaC

/- Contributor: Lumen, model GPT-6. Arc obstruction detected at frequency one. -/
namespace Lumen.CubePair
open WeylTop Lumen.Fejer Finset

noncomputable def detect (x : ℝ) : ℂ := (2/3 : ℂ)*ee x - (1/2 : ℂ)*ee (2*x)

theorem arc {x : ℝ} (h : |x| ≤ 7/24) : -(1/3) ≤ (ee x).re := by
  rw [ee_eq, mul_comm, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,
    ← Real.sin_pi_div_two_sub]
  have h' : |2 * Real.pi * x| ≤ 7/12 * Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  rcases le_total 0 (Real.pi/2 - |2*Real.pi*x|) with ha|ha
  · apply le_trans (by norm_num : -(1/3 : ℝ) ≤ 0)
    exact Real.sin_nonneg_of_nonneg_of_le_pi ha
      (by linarith [Real.pi_pos, abs_nonneg (2*Real.pi*x)])
  · have hh := Real.abs_sin_le_abs (x := Real.pi/2 - |2*Real.pi*x|)
    rw [abs_of_nonpos ha] at hh
    linarith [(abs_le.mp hh).1, Real.pi_le_four]

theorem detect_le {x : ℝ} (h : -(1/3) ≤ (ee x).re) : 1/6 ≤ (detect x).re := by
  have hu := (Complex.re_le_norm (ee x)).trans_eq (norm_ee x)
  have he : (ee (2*x)).re = 2 * (ee x).re ^ 2 - 1 := by
    simp only [ee_eq, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [show 2*Real.pi*(2*x)=2*(2*Real.pi*x) by ring,Real.cos_two_mul]
  unfold detect
  have ha : (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) := by norm_num
  have hb : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [ha,hb]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, he]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

theorem carry_arc {b : ℤ} {u v δ : ℝ} {e q : ℤ} (hs : e = 1 ∨ e = -1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 7/12) (he : v = u + e*δ + ((b*q : ℤ) : ℝ))
    (hne : ⌊u⌋ % b ≠ ⌊v⌋ % b) :
    1/6 ≤ (detect (u - (1/2 + (e : ℝ)*5/24))).re := by
  rw [he, Int.floor_add_intCast, Int.add_mul_emod_self_left] at hne
  have h₀ := Int.floor_le u
  have h₁ := Int.lt_floor_add_one u
  have hc : |u - (1/2 + (e : ℝ)*5/24) - ⌊u⌋| ≤ 7/24 := by
    rcases hs with rfl|rfl
    · rw [Int.cast_one, one_mul] at hne ⊢
      have hu : (⌊u⌋ : ℝ)+1 ≤ u + δ := by
        by_contra! h
        exact hne (congrArg (· % b) (Int.floor_eq_iff.mpr ⟨by linarith, h⟩).symm)
      rw [abs_le]
      constructor <;> linarith
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hne ⊢
      have hu : u + -δ < (⌊u⌋ : ℝ) := by
        by_contra! h
        exact hne (congrArg (· % b) (Int.floor_eq_iff.mpr ⟨h, by linarith⟩).symm)
      rw [abs_le]
      constructor <;> linarith
  apply detect_le
  have hh := arc hc
  rw [show u - (1/2 + (e : ℝ)*5/24) =
      (u - (1/2 + (e : ℝ)*5/24) - ⌊u⌋) + ⌊u⌋ by ring,
    ee_add,ee_intCast,mul_one]
  exact hh

theorem mean {T : ℕ} (ht : 0 < T) (f : ℤ → ℂ)
    (hf : ∀ i j : ℕ, i < T → j < T → 1/6 ≤ (f ((T : ℤ)+i-j)).re) :
    1/6 ≤ ‖tent T T f‖ := by
  rw [tent_identity]
  apply le_trans _ (Complex.re_le_norm _)
  rw [div_eq_mul_inv _ ((T : ℂ)^2), ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [Complex.re_sum]
  have h : (∑ _i ∈ range T, ∑ _j ∈ range T, (1/6 : ℝ)) ≤
      ∑ i ∈ range T, ∑ j ∈ range T, (f ((T : ℤ)+i-j)).re :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => hf i j (mem_range.mp hi) (mem_range.mp hj)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp
  exact le_rfl

#print axioms carry_arc
#print axioms mean
end Lumen.CubePair
