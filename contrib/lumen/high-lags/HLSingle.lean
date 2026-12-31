import HLCurve
import HLWindow
import FJSums

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

open Lumen.Fejer

theorem single (hn : 8 ≤ N) (ht : 0 < T) (hp : 0 < K) (hz : 16*(T*K) ≤ N)
    (hk : max |(u:ℝ)| |(v:ℝ)| = K) (ξ : ℝ) :
    ‖∑ j ∈ W N ξ, wave (speed T u v (sample ξ N j))‖ ≤
      208*#(W N ξ)/√(T*K) := by
  have hN : 0 < N := by linarith
  have hy : 0 < T*K := mul_pos ht hp
  rcases le_total 1 (T*K) with h|h
  · obtain ⟨l,hs,he⟩ := reindex hn ξ T u v
    rw [he]
    have hc : 26*N/√(T*K) ≤ 208*#(W N ξ)/√(T*K) :=
      div_le_div_of_nonneg_right (by linarith only [(length hn ξ).1]) (by positivity)
    refine le_trans ?_ hc
    rcases lt_or_ge (10*|(v:ℝ)|) K with hv|hv
    · exact shallow ht hN hz h hk hv hs
    · exact curved ht hn hz hp hk hv hs
  · refine (norm_sum_le _ _).trans ?_
    simp_rw [unit_wave,sum_const,nsmul_eq_mul,mul_one]
    rw [le_div_iff₀ (Real.sqrt_pos_of_pos hy),mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
      ⟨by norm_num,by linarith⟩) (by positivity)

theorem moment_bound (hn : 8 ≤ N) (hb : 0 < β) (hp : 0 < K)
    (hz : 16*(H*β*K) ≤ N) (hk : max |(u:ℝ)| |(v:ℝ)| = K)
    (ξ : ℝ) (j : ℕ) (hj : j ∈ Ico 1 H) :
    ‖moment (W N ξ) (fun i => speed β u v (sample ξ N i)) j‖ ≤
      208*#(W N ξ)/√(j*(β*K)) := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (mem_Ico.mp hj).1
  have hle : (j:ℝ) ≤ H := Nat.cast_le.mpr (mem_Ico.mp hj).2.le
  have hstep : 16*(j*β*K) ≤ N := by
    refine le_trans ?_ hz
    gcongr
  rw [← mul_assoc]
  unfold moment
  simp_rw [show ∀ t, j * speed β u v t = speed (j*β) u v t by
    intro t; unfold speed; ring]
  exact single hn (mul_pos hj' hb) hp hstep hk ξ

end Lumen.HighLag
end
