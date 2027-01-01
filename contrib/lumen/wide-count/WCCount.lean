import WCSum
import GRRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.WideCount
open Finset Real Lumen.UniformTransfer Lumen.Endpoint Lumen.CleanStep
open scoped Classical
variable {b n i k d T s : ℕ} {N ξ c γ M δ : ℝ} {Z : Finset ℕ}

open Lumen.GridRows Lumen.NearVertex

def share (b : ℕ) (Z : Finset ℕ) (N ξ : ℝ) (i : ℕ) : ℝ :=
  (#(good b i Z N ξ):ℝ) / #(wide N ξ)

theorem rounding (hn : 0 < N) (ξ : ℝ) :
    |(#(wide N ξ):ℝ) - N*(99/200)| < 1 := by
  have he : wide N ξ = window ξ N (1/2) (99/200) := by
    rw [wide,window,show N*(1/2) = N/2 by ring,
      show N*(1/2+99/200) = 199*N/200 by ring]
  rw [he]
  exact window_card hn (by norm_num) ξ _

theorem samples (hn : 5 ≤ N) (ξ : ℝ) : N/4 ≤ (#(wide N ξ):ℝ) := by
  have he := (abs_lt.mp (rounding (by linarith : 0 < N) ξ)).1
  linarith

theorem propagate {f : ℕ → ℝ} (hb : 2 ≤ b) (hr : room b n d)
    (hγ : 0 < γ) (hM : 0 < M) (hg : startBase γ ≤ b)
    (ht : ⌈(100:ℝ)/γ⌉₊ ≤ T) (hd : T ≤ d) (ha : increments b n T d γ M f)
    (hδ : 0 < δ) (he : 2*M*C/(b:ℝ)^25 ≤ δ/2)
    (hl : δ ≤ f T / normalizer b n T) :
    δ/2 * (1/(4:ℝ)^d) ≤ f d := by
  have h := (abs_le.mp ((transfer hb hr hγ hM hg ht hd ha).trans he)).1
  have h1 : δ/2 ≤ f d / normalizer b n d := by linarith
  exact (mul_le_mul_of_nonneg_left (mass hb hr) (by positivity : 0 ≤ δ/2)).trans
    ((le_div_iff₀ (positive hb hr)).mp h1)

theorem count (hn : 5 ≤ N) (hδ : 0 < δ)
    (ha : δ/2 * (1/(4:ℝ)^s) ≤ share b Z N ξ s) :
    δ*N/(8*4^s) ≤ (#(good b s Z N ξ):ℝ) := by
  have hw := samples hn ξ
  have hp : 0 < (#(wide N ξ):ℝ) := by linarith
  have h := (le_div_iff₀ hp).mp ha
  exact (show δ*N/(8*4^s) = δ/2*(1/4^s)*(N/4) by ring).le.trans
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans h)

end Lumen.WideCount
end
