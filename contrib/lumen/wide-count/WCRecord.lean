import WCCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WideCount
open Finset Real Lumen.UniformTransfer Lumen.Endpoint Lumen.CleanStep
open scoped Classical
variable {b n i k d T s : ℕ} {N ξ c γ M δ : ℝ} {Z : Finset ℕ}

open Lumen.GridRows

def threshold (M δ : ℝ) := ⌈(4*M*C/δ)^((1:ℝ)/25)⌉₊

theorem threshold_ok (hb : 2 ≤ b) (hM : 0 < M) (hδ : 0 < δ) (h : threshold M δ ≤ b) :
    2*M*C/(b:ℝ)^25 ≤ δ/2 := by
  have hp := C_pos
  have he := pow_le_pow_left₀ (by positivity) (Nat.ceil_le.mp h) 25
  rw [← rpow_mul_natCast (by positivity : 0 ≤ 4*M*C/δ),
    show (1:ℝ)/25*((25:ℕ):ℝ) = 1 by norm_num,rpow_one,div_le_iff₀ hδ] at he
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

def rowsNeeded (δ N : ℝ) (s : ℕ) := ⌊δ*N/(8*4^s)⌋₊

theorem enough (h : 8*4^s ≤ δ*N) : 0 < rowsNeeded δ N s := by
  exact Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr h)

/-- C4.41 §5 conditional on the start and the one-step estimate on the wider interval. -/
theorem wide_lower (hb : b = 10*s) (hs : 0 < s) (hn : 5 ≤ N)
    (hγ : 0 < γ) (hM : 0 < M) (hδ : 0 < δ)
    (hg : startBase γ ≤ b) (he : threshold M δ ≤ b)
    (ht : ⌈(100:ℝ)/γ⌉₊ ≤ T) (hd : T ≤ s)
    (ha : ∀ Z ⊆ range b, 7*s ≤ #Z → ∀ ξ : ℝ, 0 ≤ ξ → ξ < 1 →
      δ ≤ share b Z N ξ T / normalizer b (#Z) T ∧
      increments b (#Z) T s γ M (share b Z N ξ)) :
    lowerCount b s (rowsNeeded δ N s) N := by
  intro Z hZ hz ξ h0 h1
  have hb' : 2 ≤ b := by omega
  obtain ⟨hl,hstep⟩ := ha Z hZ hz ξ h0 h1
  have hr : room b (#Z) s := sufficient (by omega) (by omega)
  have hp := propagate hb' hr hγ hM hg ht hd hstep hδ (threshold_ok hb' hM hδ he) hl
  have hlo := (Nat.floor_le (show 0 ≤ δ*N/(8*4^s) by positivity)).trans (count hn hδ hp)
  exact Nat.cast_le.mp hlo

end Lumen.WideCount
end
