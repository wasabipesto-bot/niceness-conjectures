import CRAverage

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousResponse
open Finset Real MeasureTheory Lumen.NearVertex Lumen.HighLag Lumen.Translate
open scoped BigOperators Classical
variable {n H : ℕ} {N ξ β K a : ℝ} {k : ℤ × ℤ} {f : ℝ → ℝ}

def continuousPower (H : ℕ) (β : ℝ) (k : ℤ × ℤ) : ℝ :=
  4 * ∫ t in Set.Ico (1/2:ℝ) (3/4), ‖pulse H β t k‖^2

theorem auxiliary (H : ℕ) (β K : ℝ) :
    ∃ n : ℕ, 0 < n ∧ 8 ≤ 4*(n:ℝ) ∧ 16*(H*β*K) ≤ 4*(n:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (4*(H*β*K)))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  exact ⟨n,Nat.cast_pos.mp (by linarith only [h1] : (0:ℝ) < n),
    by linarith only [h1],by linarith only [h2]⟩

theorem pulse_transfer {C : ℝ} (H : ℕ) (β K : ℝ) (k : ℤ × ℤ)
    (h : ∀ N : ℝ, 8 ≤ N → 16*(H*β*K) ≤ N → ∀ ξ : ℝ, HighLag.response H N ξ β k.1 k.2 ≤ C) :
    continuousPower H β k ≤ C := by
  obtain ⟨n,hn,h8,hstep⟩ := auxiliary H β K
  have hf : Continuous (fun t => ‖pulse H β t k‖^2) := by
    unfold pulse Fejer.block KL.wave Translate.slope
    fun_prop
  apply transfer hn hf
  intro x _
  change Sampled.response H (4*n) x β k ≤ _
  rw [Translated.match_response]
  exact h _ h8 hstep x

theorem bound (hb : 0 < β) (hp : 0 < K) (hH : 0 < H)
    (hk : max |(k.1:ℝ)| |(k.2:ℝ)| = K) :
    continuousPower H β k ≤ 1/(H:ℝ) + 832/√(H*β*K) :=
  pulse_transfer H β K k (fun _ hn hz => HighLag.estimate hn hb hp hH hz hk)

theorem decay (hb : 0 < β) (hp : 0 < K) (hH : 0 < H)
    (hk : max |(k.1:ℝ)| |(k.2:ℝ)| = K)
    (ha : 0 < a) (hh : 1 ≤ a*H) (hl : 1 ≤ a^2*(H*β*K)) :
    continuousPower H β k ≤ 833*a :=
  pulse_transfer H β K k (fun _ hn hz => HighLag.saving hn hb hp hH hz hk ha hh hl)

end Lumen.ContinuousResponse
end
