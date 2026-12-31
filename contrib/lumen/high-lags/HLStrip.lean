import HLShape

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

theorem rate_bound (ht : 0 < T) (hn : 0 < N) (hz : 16*(T*K) ≤ N)
    (hk : max |(u:ℝ)| |(v:ℝ)| = K) {x : ℝ} (hx : grid ξ N x ∈ Set.Icc (0:ℝ) 1) :
    |rate T N ξ u v x| ≤ 1/2 := by
  rw [rate,abs_mul,abs_of_pos (div_pos ht hn)]
  refine (mul_le_mul_of_nonneg_left (limits hk hx).1 (div_pos ht hn).le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hn]
  linarith only [hz]

theorem strip (ht : 0 < T) (hn : 0 < N) (hz : 16*(T*K) ≤ N)
    (hk : max |(u:ℝ)| |(v:ℝ)| = K) (hv : 10*|(v:ℝ)| < K)
    (hs : ∀ x ∈ between l 1 n, grid ξ N x ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : ℤ, ∀ x ∈ between l 1 n, (z:ℝ)+T*K/N ≤ 1*rate T N ξ u v x ∧
      1*rate T N ξ u v x ≤ z+1-T*K/N := by
  have hsmall : T*K/N ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have hu : |(u:ℝ)| = K := by
    rcases max_choice |(u:ℝ)| |(v:ℝ)| with h|h
    · exact h.symm.trans hk
    · linarith only [h,hk,hv,abs_nonneg (v:ℝ)]
  rcases le_total 0 (u:ℝ) with h|h
  · refine ⟨0,fun x hx => ?_⟩
    rw [abs_of_nonneg h] at hu
    rw [Int.cast_zero,zero_add,one_mul]
    refine ⟨?_,by linarith only [(abs_le.mp (rate_bound ht hn hz hk (hs x hx))).2,hsmall]⟩
    rw [rate,← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos ht hn).le
    unfold bend
    linarith only [hu,hv,(abs_le.mp (limits hk (hs x hx)).2).1,abs_nonneg (v:ℝ)]
  · refine ⟨-1,fun x hx => ?_⟩
    rw [abs_of_nonpos h] at hu
    rw [Int.cast_neg,Int.cast_one,one_mul,neg_add_cancel,zero_sub]
    refine ⟨by linarith only [(abs_le.mp (rate_bound ht hn hz hk (hs x hx))).1,hsmall],?_⟩
    rw [rate,← div_mul_eq_mul_div,← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos ht hn).le
    unfold bend
    linarith only [hu,hv,(abs_le.mp (limits hk (hs x hx)).2).2,abs_nonneg (v:ℝ)]

theorem shallow (ht : 0 < T) (hn : 0 < N) (hz : 16*(T*K) ≤ N) (hp : 1 ≤ T*K)
    (hk : max |(u:ℝ)| |(v:ℝ)| = K) (hv : 10*|(v:ℝ)| < K)
    (hs : ∀ x ∈ between l 1 n, grid ξ N x ∈ Set.Icc (0:ℝ) 1) :
    ‖∑ j ∈ range n, wave (signal T N ξ u v (point l 1 j))‖ ≤ 26*N/√(T*K) := by
  obtain ⟨z,hz'⟩ := strip ht hn hz hk hv hs
  have hk' : 0 < T*K := by linarith
  have hd : 0 < T*K/N := div_pos hk' hn
  have hsmall : T*K/N ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  obtain ⟨h1,h2⟩ := first_derivative hd hsmall zero_lt_one
    (fun x _ => (derivative T N ξ u v x).continuousAt.continuousWithinAt)
    (fun x _ => derivative T N ξ u v x) hz' (ordered ht hn u v ξ _)
  refine (h1.trans h2).trans ?_
  have hroot : √(T*K) ≤ T*K := Real.sqrt_le_iff.mpr ⟨hk'.le,by nlinarith⟩
  rw [div_le_div_iff₀ (mul_pos pi_pos hd) (Real.sqrt_pos_of_pos hk')]
  field_simp
  nlinarith only [hroot,hk',mul_le_mul_of_nonneg_right Real.two_le_pi hk'.le]

end Lumen.HighLag
end
