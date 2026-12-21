import WeylTop.VanDerCorput

/- Contributor: Lumen, model GPT-6. From an empty interval to a large sum. -/
open Finset WeylTop
namespace Lumen.Count

noncomputable def kernel (K : ℕ) (x : ℝ) :=
  ‖∑ j ∈ range K, ee ((j : ℝ) * x)‖ ^ 2

theorem expand (K : ℕ) (x : ℝ) :
    kernel K x = K + 2 * ∑ h ∈ Ico 1 K, ((K-h : ℕ) : ℝ) * (ee (h*x)).re := by
  unfold kernel
  rw [norm_sq_sum_eq, sum_pairs_reindex (fun i j => ee (j*x) * (starRingEnd ℂ) (ee (i*x))) K]
  have h : ∀ i j : ℕ, ee (((i+j : ℕ) : ℝ)*x) * (starRingEnd ℂ) (ee (i*x)) = ee (j*x) := by
    intro i j
    rw [ee_mul_conj, Nat.cast_add, add_mul, add_sub_cancel_left]
  simp only [h]
  simp [norm_ee, Complex.re_sum]

theorem small (U K : ℕ) (hU : 1 ≤ U) (hK : K = U^2) (x : ℝ)
    (hx : (U : ℝ)⁻¹ < distInt x) : kernel K x ≤ K/4 := by
  have hu : (0 : ℝ) < U := by exact_mod_cast hU
  have h := linear_sum_bound 0 x K
  simp only [zero_add, mul_comm x] at h
  have he : ‖∑ j ∈ range K, ee ((j : ℝ) * x)‖ ≤ U/2 := by
    have hm := mul_le_mul_of_nonneg_left hx.le (norm_nonneg (∑ j ∈ range K, ee ((j : ℝ)*x)))
    have ht := hm.trans h
    rw [← div_eq_mul_inv, div_le_iff₀ hu] at ht
    linarith
  unfold kernel
  rw [show (K : ℝ) = (U : ℝ)^2 by exact_mod_cast hK]
  nlinarith [norm_nonneg (∑ j ∈ range K, ee ((j : ℝ) * x))]

theorem force (U K M : ℕ) (hU : 1 ≤ U) (hK : K = U^2) (hM : 4*K ≤ M)
    (f : ℕ → ℝ) (avoid : ∀ n ∈ Ico 1 M, (U : ℝ)⁻¹ < distInt (f n)) :
    ∃ h ∈ Ico 1 K, (M : ℝ)/(8*K) ≤ ‖∑ n ∈ range M, ee (h*f n)‖ := by
  have hk : 1 ≤ K := by rw [hK]; exact Nat.one_le_pow _ _ hU
  have hm : 1 ≤ M := by omega
  have kr : (0 : ℝ) < K := by exact_mod_cast hk
  have mr : (0 : ℝ) < M := by exact_mod_cast hm
  have km : 4*(K : ℝ) ≤ M := by exact_mod_cast hM
  have up : ∑ n ∈ range M, kernel K (f n) ≤ K^2 + (M : ℝ)*(K/4) := by
    have aux (n : ℕ) (hn : n ∈ range M) :
        kernel K (f n) ≤ (if n = 0 then (K : ℝ)^2 else 0) + K/4 := by
      split
      · have ha : ‖∑ j ∈ range K, ee ((j : ℝ)*f n)‖ ≤ K := by
          simpa [norm_ee] using norm_sum_le (range K) (fun j => ee ((j : ℝ)*f n))
        unfold kernel
        exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) ha 2) (by positivity)
      · rename_i hn0
        simpa using small U K hU hK (f n) (avoid n (mem_Ico.mpr ⟨by omega,mem_range.mp hn⟩))
    have t := sum_le_sum aux
    simpa [sum_add_distrib, show 0 < M from hm] using t
  by_contra! bad
  have lo : -(K * (M:ℝ) / 8) ≤
      ∑ h ∈ Ico 1 K, ((K-h : ℕ) : ℝ) * (∑ n ∈ range M, ee (h*f n)).re := by
    have hb (h : ℕ) (hh : h ∈ Ico 1 K) :
        -(M : ℝ)/8 ≤ ((K-h : ℕ) : ℝ) * (∑ n ∈ range M, ee (h*f n)).re := by
      let z := ∑ n ∈ range M, ee (h*f n)
      have h1 : -‖z‖ ≤ z.re := (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le z.re)
      have h2 : ((K-h : ℕ) : ℝ) * ‖z‖ ≤ K * ((M:ℝ)/(8*K)) :=
        mul_le_mul (by exact_mod_cast Nat.sub_le K h) (bad h hh).le (norm_nonneg _) kr.le
      have h3 : K * ((M:ℝ)/(8*K)) = M/8 := by field_simp
      rw [h3] at h2
      exact le_trans (by rw [mul_neg]; linarith) (mul_le_mul_of_nonneg_left h1 (by positivity))
    refine le_trans ?_ (sum_le_sum hb)
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    have hle : ((K-1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    nlinarith
  simp_rw [expand] at up
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum, sum_comm] at up
  simp_rw [← mul_sum, ← Complex.re_sum] at up
  nlinarith

end Lumen.Count
