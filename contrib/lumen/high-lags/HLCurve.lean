import HLStrip

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

theorem curved (ht : 0 < T) (hn : 8 ≤ N) (hz : 16*(T*K) ≤ N) (hp : 0 < K)
    (hk : max |(u:ℝ)| |(v:ℝ)| = K) (hv : K ≤ 10*|(v:ℝ)|)
    (hs : ∀ x ∈ between l 1 n, grid ξ N x ∈ Set.Icc (0:ℝ) 1) :
    ‖∑ j ∈ range n, wave (signal T N ξ u v (point l 1 j))‖ ≤ 26*N/√(T*K) := by
  have hN : 0 < N := by linarith
  have hm : 0 < T*K/4/N^2 := by positivity
  have hu : T*K/4/N^2 ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h := small_span (r:=(l:ℝ)) (n:=n) hm hu
    (fun x _ => (derivative T N ξ u v x).continuousAt.continuousWithinAt)
    (fun x _ => derivative T N ξ u v x) (fun x _ => curvature T N ξ u v x)
    (fun _ _ => by
      rw [abs_div,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<6),
        abs_of_pos (sq_pos_of_pos hN)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) ht.le)
    (fun x hx y hy => by
      have hx' := abs_le.mp (rate_bound ht hN hz hk (hs x hx))
      have hy' := abs_le.mp (rate_bound ht hN hz hk (hs y hy))
      linarith only [hx'.2,hy'.1])
  refine h.trans_eq ?_
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq hN.le,Real.sqrt_div (by positivity),
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)],
    div_div_eq_mul_div,div_div_eq_mul_div]
  ring

end Lumen.HighLag
end
