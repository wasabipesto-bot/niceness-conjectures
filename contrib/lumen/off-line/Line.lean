import Denominator

/- Contributor: Lumen, model GPT-6. Determinant and axis tests in XII15 Lemma D. -/
namespace Lumen.Projection

noncomputable def size (v : Vec) : ℝ := Real.sqrt ((v.1 : ℝ)^2 + (v.2 : ℝ)^2)

noncomputable def cost (m : ℕ) (x R : ℤ) (Q : ℕ) (v : Vec) : ℝ :=
  den m x R Q v * (Q : ℝ) * size v

def Small (m : ℕ) (x R : ℤ) (Q : ℕ) (v : Vec) : Prop :=
  v ≠ 0 ∧ cost m x R Q v < Real.sqrt ((m : ℝ) / d m x)

theorem hadamard (v w : Vec) :
    |(det v w : ℝ)| ≤ size v * size w := by
  unfold size det
  push_cast
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow _ (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith [sq_nonneg ((v.1 : ℝ)*w.1 + (v.2 : ℝ)*w.2)]

theorem determinant {m Q : ℕ} (hm : 0 < m) (hq : 0 < Q)
    (x R : ℤ) (v w : Vec) (hne : det v w ≠ 0) :
    (m : ℝ) ≤ d m x * cost m x R Q v * cost m x R Q w := by
  have hv : 0 < den m x R Q v := (reduce hm _).1
  have hw : 0 < den m x R Q w := (reduce hm _).1
  have hh := pay hm (x^3) _
    (mul_ne_zero (by positivity) hne) ((red_dvd hm _ _).mpr (det_dvd hm x R Q v w))
  push_cast at hh
  rw [abs_mul, abs_of_nonneg (by positivity)] at hh
  unfold cost d
  exact hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hadamard v w) (by positivity)) (by positivity)).trans_eq (by ring))

theorem collinear {m Q : ℕ} (hm : 0 < m) (hq : 0 < Q)
    {x R : ℤ} {v w : Vec} (hv : Small m x R Q v) (hw : Small m x R Q w) :
    det v w = 0 := by
  by_contra h
  have hd : 0 < d m x := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  have hd' : (0 : ℝ) < d m x := by exact_mod_cast hd
  have hv0 : 0 ≤ cost m x R Q v := by unfold cost size; positivity
  have hw0 : 0 ≤ cost m x R Q w := by unfold cost size; positivity
  have ht := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hv.2.le hw.2 hw0
    (lt_of_le_of_lt hv0 hv.2)
  rw [← sq, Real.sq_sqrt (by positivity), lt_div_iff₀ hd'] at ht
  linarith [determinant hm hq x R v w h]

private theorem axis_bound (m d q a c : ℝ) (hm : 0 < m) (hd : 0 < d)
    (hq : 0 < q) (ha : 0 < a) (hs : c < Real.sqrt (m/d))
    (hpay : m ≤ a * q * c) (hscale : a^2 * q^2 ≤ m*d) : False := by
  have hl := lt_of_le_of_lt hpay (mul_lt_mul_of_pos_left hs (by positivity))
  have hr : (a*q*Real.sqrt (m/d))^2 ≤ m^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← mul_div_assoc, div_le_iff₀ hd]
    linarith [mul_le_mul_of_nonneg_right hscale hm.le]
  exact (not_lt.mpr ((sq_le_sq₀ (by positivity) hm.le).mp hr)) hl

theorem off_axes {m Q : ℕ} (hm : 0 < m) (hq : 0 < Q) {x R : ℤ}
    (hR : R*x^2 ≡ g m x [ZMOD (m : ℤ)])
    (hdq : (Q : ℝ)^2 * d m x ≤ m)
    (hgq : (Q : ℝ)^2 * (g m x : ℝ)^4 ≤ m * (d m x : ℝ))
    {v : Vec} (hv : Small m x R Q v) : v.1 ≠ 0 ∧ v.2 ≠ 0 := by
  have hd : 0 < d m x := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  have hg : 0 < g m x := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  rcases v with ⟨l,n⟩
  change l ≠ 0 ∧ n ≠ 0
  constructor
  · rintro rfl
    have hn : n ≠ 0 := fun h => hv.1 (by rw [h]; rfl)
    apply axis_bound m (d m x) Q ((g m x : ℝ)^2) _ (by positivity) (by positivity)
      (by positivity) (by positivity) hv.2
    · unfold cost size
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, Real.sqrt_sq_eq_abs]
      exact (vaxis hm hq x R n hR hn).trans_eq (by ring)
    · linarith
  · rintro rfl
    have hl : l ≠ 0 := fun h => hv.1 (by rw [h]; rfl)
    apply axis_bound m (d m x) Q (d m x) _ (by positivity) (by positivity)
      (by positivity) (by positivity) hv.2
    · unfold cost size
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Real.sqrt_sq_eq_abs]
      exact (haxis hm hq x R l hl).trans_eq (by ring)
    · linarith [mul_le_mul_of_nonneg_right hdq (Nat.cast_nonneg (α := ℝ) (d m x))]

noncomputable def factor (m : ℕ) (x : ℤ) (Q : ℕ) : ℝ :=
  Real.sqrt Q * Real.sqrt (Real.sqrt ((d m x : ℝ) / m))

theorem non_small {m : ℕ} (hm : 0 < m) (Q : ℕ) (x R : ℤ)
    (v : Vec) (hne : v ≠ 0) (hs : ¬Small m x R Q v) :
    1 / Real.sqrt (den m x R Q v) ≤ factor m x Q * Real.sqrt (size v) := by
  have hd : 0 < d m x := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  have hr : 0 < den m x R Q v := (reduce hm _).1
  have hc : Real.sqrt ((m : ℝ) / d m x) ≤ cost m x R Q v :=
    le_of_not_gt fun h => hs ⟨hne,h⟩
  have hi : Real.sqrt ((m : ℝ) / d m x) * Real.sqrt ((d m x : ℝ) / m) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (m : ℝ) / d m x * ((d m x : ℝ) / m) = 1
      by field_simp, Real.sqrt_one]
  have hu := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg ((d m x : ℝ)/m))
  rw [hi] at hu
  unfold cost at hu
  have hv : 0 ≤ size v := Real.sqrt_nonneg _
  unfold factor
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hv,
    div_le_iff₀ (by positivity)]
  linarith

/-- A direction can be selected even when the small set is empty. -/
theorem exists_line {m Q : ℕ} (hm : 0 < m) (hq : 0 < Q) (x R : ℤ) :
    ∃ v : Vec, v ≠ 0 ∧ ∀ w : Vec, Small m x R Q w → det v w = 0 := by
  by_cases h : ∃ w : Vec, Small m x R Q w
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, hv.1, fun _ hw => collinear hm hq hv hw⟩
  · exact ⟨(1,1), by decide, fun w hw => False.elim (h ⟨w, hw⟩)⟩


theorem small_iff {m Q : ℕ} (hq : 0 < Q) (x R : ℤ) (v : Vec) (h : v ≠ 0) :
    Small m x R Q v ↔ (den m x R Q v : ℝ) <
      Real.sqrt ((m : ℝ) / d m x) / (Q * size v) := by
  have hv : 0 < size v := by
    unfold size
    apply Real.sqrt_pos_of_pos
    by_cases ha : v.1 = 0
    · have hb : v.2 ≠ 0 := fun hb => h (Prod.ext ha hb)
      have hc : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hb
      positivity
    · have hc : (v.1 : ℝ) ≠ 0 := by exact_mod_cast ha
      positivity
  rw [lt_div_iff₀ (by positivity), ← mul_assoc]
  exact and_iff_right h

theorem exists_non_axis {m Q : ℕ} (hm : 0 < m) (hq : 0 < Q) (x R : ℤ)
    (hR : R*x^2 ≡ g m x [ZMOD (m : ℤ)])
    (hdq : (Q : ℝ)^2 * d m x ≤ m)
    (hgq : (Q : ℝ)^2 * (g m x : ℝ)^4 ≤ m * (d m x : ℝ)) :
    ∃ v : Vec, v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ ∀ w : Vec, Small m x R Q w → det v w = 0 := by
  by_cases h : ∃ w : Vec, Small m x R Q w
  · obtain ⟨v, hv⟩ := h
    obtain ⟨hl, hn⟩ := off_axes hm hq hR hdq hgq hv
    exact ⟨v, hl, hn, fun _ hw => collinear hm hq hv hw⟩
  · exact ⟨(1,1), by decide, by decide, fun w hw => False.elim (h ⟨w, hw⟩)⟩

#print axioms determinant
#print axioms small_iff
#print axioms collinear
#print axioms exists_non_axis
#print axioms non_small
end Lumen.Projection
