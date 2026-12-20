import Spacing

/- Contributor: Lumen, model GPT-6. Large differenced sums and the leading coefficient. -/

open Finset WeylTop
namespace Lumen.Quadratic

/-- Count near returns at the *ambient* scale M even if the input stops at N. -/
private theorem many_shifts (A B d : ℝ) (N M : ℕ) (hNM : N ≤ M)
    (hd : 0 < d) (hM : 0 < (M : ℝ)) (hsize : 4 ≤ d ^ 2 * M)
    (hs : d * M ≤ ‖∑ x ∈ range N, ee (A * (x : ℝ) ^ 2 + B * x)‖) :
    d ^ 2 / 4 * M ≤ (((Icc 1 M).filter fun h : ℕ =>
      distInt (h * (2 * A)) ≤ 4 / (d ^ 2 * M)).card : ℝ) := by
  let P := fun x : ℕ => A * (x : ℝ) ^ 2 + B * x
  let T := fun h : ℕ => ‖∑ x ∈ range (N - h), ee (P (x + h) - P x)‖
  let good := fun h : ℕ => distInt (h * (2 * A)) ≤ 4 / (d ^ 2 * M)
  have hbound (h : ℕ) : T h ≤ d ^ 2 * M / 8 + if good h then (M : ℝ) else 0 := by
    split
    · calc
        T h ≤ ∑ x ∈ range (N - h), ‖ee (P (x + h) - P x)‖ := norm_sum_le _ _
        _ = ((N - h : ℕ) : ℝ) := by simp [norm_ee]
        _ ≤ M := by exact_mod_cast (Nat.sub_le N h).trans hNM
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rename_i hbad
      have he (x : ℕ) : P (x + h) - P x =
          A * (h : ℝ) ^ 2 + B * h + h * (2 * A) * x := by
        unfold P
        push_cast
        ring
      have hlin : T h * distInt (h * (2 * A)) ≤ 1 / 2 := by
        unfold T
        simp_rw [he]
        exact linear_sum_bound _ _ _
      have hlarge := (div_lt_iff₀ (by positivity : 0 < d ^ 2 * M)).mp (not_le.mp hbad)
      rw [add_zero]
      have hv : 0 < distInt (h * (2 * A)) := lt_trans (by positivity) (not_le.mp hbad)
      apply (mul_le_mul_iff_of_pos_right hv).mp
      linarith
  have hsub : Ico 1 N ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨hl, hr⟩ := mem_Ico.mp hx
    exact mem_Icc.mpr ⟨hl, hr.le.trans hNM⟩
  have htot : ∑ h ∈ Ico 1 N, T h ≤
      (M : ℝ) * (d ^ 2 * M / 8) + ((Icc 1 M).filter good).card * (M : ℝ) := by
    calc
      _ ≤ ∑ h ∈ Icc 1 M, T h :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ h ∈ Icc 1 M, (d ^ 2 * M / 8 + if good h then (M : ℝ) else 0) :=
        sum_le_sum fun h _ => hbound h
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hsq : (d * M) ^ 2 ≤ (N : ℝ) + 2 * ∑ h ∈ Ico 1 N, T h :=
    (pow_le_pow_left₀ (by positivity) hs 2).trans (van_der_corput P N)
  apply (mul_le_mul_iff_of_pos_right hM).mp
  change d ^ 2 / 4 * M * M ≤ (((Icc 1 M).filter good).card : ℝ) * M
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  linarith [mul_le_mul_of_nonneg_right hsize hM.le]

/-- The lower bound on M can be relaxed to 512/d⁴. -/
theorem leading (A B d : ℝ) (N M : ℕ) (hNM : N ≤ M)
    (hd : 0 < d) (hd1 : d ≤ 1) (hM : 512 / d ^ 4 ≤ M)
    (hs : d * M ≤ ‖∑ x ∈ range N, ee (A * (x : ℝ) ^ 2 + B * x)‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ 32 / d ^ 2 ∧ q ≤ M ∧
      distInt (2 * q * A) ≤ 256 / (d ^ 4 * M ^ 2) := by
  have hM' : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have h512 := (div_le_iff₀ (by positivity)).mp hM
  have h512' : 512 ≤ d ^ 2 * M := by
    have hl : d ^ 4 ≤ d ^ 2 := by nlinarith [sq_nonneg d]
    linarith [mul_le_mul_of_nonneg_right hl hM'.le]
  have hε : 4 / (d ^ 2 * M) ≤ d ^ 2 / 4 / 32 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hH : 16 / (d ^ 2 / 4) ≤ M := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨q, hq, hq', hdist⟩ := spacing (2 * A) (d ^ 2 / 4) (4 / (d ^ 2 * M)) M
    (by positivity) (by linarith) (by positivity) hε hH
    (many_shifts A B d N M hNM hd hM' (by linarith) hs)
  have hq32 : (q : ℝ) ≤ 32 / d ^ 2 := hq'.trans_eq (by ring)
  refine ⟨q, hq, hq32, Nat.cast_le (α := ℝ) |>.mp (hq32.trans ?_), ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [show 2 * (q : ℝ) * A = q * (2 * A) by ring]
    exact hdist.trans_eq (by field_simp; ring)

#print axioms leading
end Lumen.Quadratic
