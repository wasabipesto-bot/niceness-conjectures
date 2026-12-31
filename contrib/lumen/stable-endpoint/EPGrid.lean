import EPChange

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Endpoint
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips
open scoped BigOperators Classical
variable {b d k m n : ℕ} {x y t u R δ s c γ N ξ : ℝ}

def failures (b d : ℕ) (s N ξ : ℝ) :=
  (window ξ N (1/2) (1/4)).filter fun j => ¬ stable b d s (sample ξ N j)

theorem covered (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hn : 0 < N) (hs : 2*(d:ℝ) ≤ s) (ξ : ℝ) :
    failures b d s N ξ ⊆ boundary (window ξ N (1/2) (1/4)) (points (level b d c) N ξ)
      (b^(splitIndex c d)) ((b:ℝ)^(-(splitIndex c d:ℝ)-γ*d/2)) := by
  intro j hj
  obtain ⟨hj,hf⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := (mem_window hn).mp hj
  have hm := split_le hc.le (by linarith only [(lt_min_iff.mp hgap).2,hγ]) d
  have hi := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hd)
  have hg : γ ≤ 1 := by linarith only [(lt_min_iff.mp hgap).2,hc]
  exact mem_filter.mpr ⟨hj,unstable hb hm hg (by linarith only [hi]) hs hl
    (by linarith only [hu]) hf⟩

theorem failure_prob (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : 2*(d:ℝ) ≤ s) (ξ : ℝ) :
    (#(failures b d s N ξ):ℝ) / #(window ξ N (1/2) (1/4)) ≤
      9*π^2 * (b:ℝ)^(-(γ*d/2)) := by
  have hp : 0 < b := by omega
  have hn := lt_of_lt_of_le (by positivity) hN
  refine le_trans ?_ (fine hb hc hγ hgap hd le_rfl hdb hN ξ)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (covered hb hc hγ hgap hd hn hs ξ))) (Nat.cast_nonneg _)

end Lumen.Endpoint
end
