import WeylTop.VanDerCorput

/- Contributor: Lumen, model GPT-6. Control the second coefficient using a maximal prefix. -/

open Finset WeylTop
namespace Lumen.Quadratic

private theorem upper_chord (x : ℝ) : ‖ee x - 1‖ ≤ 8 * |x| := by
  rw [ee_eq]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)

private theorem abel (f w : ℕ → ℂ) (L : ℕ) :
    ∑ x ∈ range L, w x * f x =
      w L * (∑ x ∈ range L, f x) +
        ∑ x ∈ range L, (w x - w (x + 1)) * (∑ y ∈ range (x + 1), f y) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ (fun x =>
      (w x - w (x + 1)) * (∑ y ∈ range (x + 1), f y)), sum_range_succ f L]
    ring

/-- The overlap need not be nonempty. The boundary identity works even when L < t. -/
private theorem boundary (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ = 1) (L t : ℕ) :
    ‖∑ x ∈ range L, (f (x + t) - f x)‖ ≤ 2 * (t : ℝ) := by
  have he : ∑ x ∈ range L, (f (x + t) - f x) =
      ∑ x ∈ range t, (f (x + L) - f x) := by
    rw [sum_sub_distrib, sum_sub_distrib]
    simp_rw [Nat.add_comm _ t, Nat.add_comm _ L]
    have h := sum_range_add f t L
    rw [Nat.add_comm t L, sum_range_add f L t] at h
    linear_combination -h
  rw [he]
  calc
    _ ≤ ∑ x ∈ range t, ‖f (x + L) - f x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ range t, (2 : ℝ) := by
      apply sum_le_sum
      intro x _
      exact (norm_sub_le _ _).trans (by rw [hf, hf]; norm_num)
    _ = _ := by simp [mul_comm]

private noncomputable def weight (ν : ℝ) (q x : ℕ) : ℂ :=
  ee (ν * (2 * x + 2 * q)) - 1

private theorem variation (ν : ℝ) (q x : ℕ) :
    ‖weight ν q x - weight ν q (x + 1)‖ ≤ 16 * |ν| := by
  have he : weight ν q x - weight ν q (x + 1) =
      -(ee (ν * (2 * x + 2 * q)) * (ee (2 * ν) - 1)) := by
    unfold weight
    push_cast
    rw [show ν * (2 * ((x : ℝ) + 1) + 2 * q) = ν * (2 * x + 2 * q) + 2 * ν by ring,
      ee_add]
    ring
  rw [he, norm_neg, norm_mul, norm_ee, one_mul]
  exact (upper_chord _).trans_eq (by rw [abs_mul, abs_two]; ring)

private theorem weighted_bound (f : ℕ → ℂ) (ν : ℝ) (q L M : ℕ) (hq : q ≤ M) (hl : L ≤ M)
    (hmax : ∀ j ≤ L, ‖∑ x ∈ range j, f x‖ ≤ ‖∑ x ∈ range L, f x‖) :
    ‖∑ x ∈ range L, weight ν q x * f x‖ ≤
      48 * M * |ν| * ‖∑ x ∈ range L, f x‖ := by
  let Z := ‖∑ x ∈ range L, f x‖
  have hz : 0 ≤ Z := norm_nonneg _
  have hw : ‖weight ν q L‖ ≤ 32 * M * |ν| := by
    refine (upper_chord _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (L : ℝ) + 2 * q)]
    have hq' : (q : ℝ) ≤ M := by exact_mod_cast hq
    have hl' : (L : ℝ) ≤ M := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_right hq' (abs_nonneg ν),
      mul_le_mul_of_nonneg_right hl' (abs_nonneg ν)]
  rw [abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  suffices 32 * M * |ν| * Z + ∑ _x ∈ range L, (16 * |ν| * Z) ≤
      48 * M * |ν| * Z by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hw hz)
      ((norm_sum_le _ _).trans (sum_le_sum ?_))) this
    intro x hx
    rw [norm_mul]
    exact mul_le_mul (variation ν q x) (hmax _ (mem_range.mp hx)) (norm_nonneg _) (by positivity)
  rw [sum_const, card_range, nsmul_eq_mul]
  have hl' : (L : ℝ) ≤ M := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ |ν| * Z)]

/-- An inverse estimate at the same q, retaining the actual error in 2qA. -/
theorem linear_transfer (A B d : ℝ) (q N M : ℕ) (hq : q ≤ M) (hNM : N ≤ M)
    (hd : 0 < d) (hM : 0 < (M : ℝ))
    (hs : d * M ≤ ‖∑ x ∈ range N, ee (A * (x : ℝ) ^ 2 + B * x)‖) :
    distInt (2 * q * B) ≤ q / (d * M) + 12 * M * distInt (2 * q * A) := by
  let f := fun x : ℕ => ee (A * (x : ℝ) ^ 2 + B * x)
  let S := fun j => ∑ x ∈ range j, f x
  have hN : N ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨L, hL, hmax⟩ := exists_max_image (range (N + 1)) (fun j => ‖S j‖) ⟨N, hN⟩
  have hLN : L ≤ N := Nat.le_of_lt_succ (mem_range.mp hL)
  have hz : d * M ≤ ‖S L‖ := hs.trans (hmax N hN)
  have hz' : 0 < ‖S L‖ := lt_of_lt_of_le (by positivity) hz
  let a := round (2 * (q : ℝ) * A)
  let ν := 2 * (q : ℝ) * A - a
  let v := ee (2 * (q : ℝ) * B)
  let W := ∑ x ∈ range L, weight ν q x * f x
  have hW : ‖W‖ ≤ 48 * M * |ν| * ‖S L‖ := weighted_bound f ν q L M hq (hLN.trans hNM)
    (fun j hj => hmax j (mem_range.mpr (Nat.lt_succ_of_le (hj.trans hLN))))
  have hshift (x : ℕ) : f (x + 2 * q) - f x =
      (v - 1) * f x + v * (weight ν q x * f x) := by
    have hp : A * (((x + 2 * q : ℕ) : ℝ) ^ 2) + B * (↑(x + 2 * q : ℕ) : ℝ) =
        2 * q * B + ν * (2 * x + 2 * q) + (A * (x : ℝ) ^ 2 + B * x) +
          ((a * (2 * x + 2 * q) : ℤ) : ℝ) := by
      unfold ν
      push_cast
      ring
    unfold f v weight
    rw [hp, ee_add, ee_intCast, ee_add, ee_add]
    ring
  have hid : (v - 1) * S L = (∑ x ∈ range L, (f (x + 2 * q) - f x)) - v * W := by
    simp_rw [hshift]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_sub_cancel_right]
  have hbound : 4 * distInt (2 * q * B) * ‖S L‖ ≤ 4 * q + 48 * M * |ν| * ‖S L‖ := by
    calc
      _ ≤ ‖v - 1‖ * ‖S L‖ :=
        mul_le_mul_of_nonneg_right (four_distInt_le_norm_ee_sub_one _) hz'.le
      _ = ‖(v - 1) * S L‖ := (norm_mul _ _).symm
      _ ≤ _ := by
        rw [hid]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (boundary f (fun _ => norm_ee _) _ _).trans_eq (by push_cast; ring)
        · rw [norm_mul, show ‖v‖ = 1 from norm_ee _, one_mul]
          exact hW
  have hdiv : (q : ℝ) / ‖S L‖ ≤ q / (d * M) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hz
  refine le_trans ?_ (add_le_add_left hdiv _)
  change distInt (2 * q * B) ≤ q / ‖S L‖ + 12 * M * |ν|
  apply (mul_le_mul_iff_of_pos_right hz').mp
  rw [add_mul, div_mul_cancel₀ _ hz'.ne']
  linarith

#print axioms linear_transfer
end Lumen.Quadratic
