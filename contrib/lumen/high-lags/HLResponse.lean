import HLTotal

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.HighLag
open Finset Real Lumen.KL Lumen.Second Lumen.NearVertex
open scoped BigOperators Classical
variable {u v l : ℤ} {T K N ξ β a : ℝ} {n H : ℕ}

def response (H : ℕ) (N ξ β : ℝ) (u v : ℤ) :=
  (∑ j ∈ W N ξ, ‖Fejer.block H (speed β u v (sample ξ N j)) / (H:ℂ)‖^2) /
    (#(W N ξ):ℝ)

theorem estimate (hn : 8 ≤ N) (hb : 0 < β) (hp : 0 < K) (hH : 0 < H)
    (hz : 16*(H*β*K) ≤ N) (hk : max |(u:ℝ)| |(v:ℝ)| = K) (ξ : ℝ) :
    response H N ξ β u v ≤ 1/(H:ℝ) + 832/√(H*β*K) := by
  have h := mean_square hH (mul_pos hb hp) (by norm_num : (0:ℝ) ≤ 208)
    (length hn ξ).2 (moment_bound hn hb hp hz hk ξ)
  rw [← mul_assoc (H:ℝ) β K,show (4:ℝ)*208 = 832 by norm_num] at h
  exact h

theorem saving (hn : 8 ≤ N) (hb : 0 < β) (hp : 0 < K) (hH : 0 < H)
    (hz : 16*(H*β*K) ≤ N) (hk : max |(u:ℝ)| |(v:ℝ)| = K)
    (ha : 0 < a) (hh : 1 ≤ a*H) (hl : 1 ≤ a^2*(H*β*K)) (ξ : ℝ) :
    response H N ξ β u v ≤ 833*a := by
  have h1 : 1/(H:ℝ) ≤ a := (div_le_iff₀ (Nat.cast_pos.mpr hH)).mpr hh
  have hx := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_one,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le] at hx
  have h2 : 832/√(H*β*K) ≤ 832*a :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hx])
  exact (estimate hn hb hp hH hz hk ξ).trans (by linarith only [h1,h2])

end Lumen.HighLag
end
