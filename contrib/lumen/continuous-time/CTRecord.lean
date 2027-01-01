import CTDiagonal
import CTScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousTime
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ}

theorem comparison (g : Grid M R N w) (hH : 0 < H) (hs : Small (poly D a))
    (hf : Regular D (poly D a)) {δ : ℝ}
    (he : ‖observed R N ξ w (fun j => powerTest H β (poly D a) (center w j)) -
      target M N ξ w (fun j => (diagonal D H β (center w j) a:ℂ))‖ ≤ δ) :
    |realAvg N ξ (fun t => ‖meanShift H β (poly D a) t (torus (curve R t))‖^2) -
      timeSpectrum D H β a| ≤ Sampled.cost D H β w + δ + 16/(N*w) := by
  have merge (x y z v : ℂ) (hx : ‖x-y‖ ≤ Sampled.cost D H β (w/2))
      (hy : ‖y-z‖ ≤ δ) (hz : ‖z-v‖ ≤ 16/(N*w) + Sampled.cost D H β (w/2)) :
      ‖x-v‖ ≤ Sampled.cost D H β w + δ + 16/(N*w) := by
    rw [show x-v = (x-y)+(y-z)+(z-v) by ring]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hx hy)) hz).trans_eq (by unfold Sampled.cost; ring))
  have hc := merge _ _ _ _ (freeze g hH hs hf β ξ) he (from_target g hH hs hf β ξ)
  unfold atCurve powerTest at hc
  rw [cast_avg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hc
  exact hc

theorem time_mean (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hH : 0 < H) (h : H*|β| ≤ (b:ℝ)^(-(γ*i)))
    (hs : Small (poly (cutoff b i c γ) a))
    (hf : Regular (cutoff b i c γ) (poly (cutoff b i c γ) a)) (ξ : ℝ) :
    let D := cutoff b i c γ
    let R := level b i c
    |realAvg N ξ (fun t => ‖meanShift H β (poly D a) t (torus (curve R t))‖^2) -
      timeSpectrum D H β a| ≤ (512*π+1)*(b:ℝ)^(-3*γ*i) := by
  have hg := record_grid hb hc hγ hgap hi hid hN
  have he := frozen hb hc hγ hgap hi hid hdb hN hH hs β ξ (center (width (cells b i c γ)))
  exact (comparison hg hH hs hf he).trans (total hb hc hγ hgap hi hid hN h)

theorem reduction (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hH : 0 < H) (h : H*|β| ≤ (b:ℝ)^(-(γ*i)))
    (hs : Small (poly (cutoff b i c γ) a))
    (hf : Regular (cutoff b i c γ) (poly (cutoff b i c γ) a)) (ξ : ℝ)
    (G : ℝ → ℂ) (hG : ∀ j ∈ window ξ N (1/2) (1/4), ‖G (sample ξ N j)‖ ≤ 1) :
    let D := cutoff b i c γ
    let R := level b i c
    ‖empirical N ξ (fun t => G t * meanShift H β (poly D a) t (torus (curve R t)))‖^2 ≤
      timeSpectrum D H β a + (512*π+1)*(b:ℝ)^(-3*γ*i) := by
  have he := time_mean hb hc hγ hgap hi hid hdb hN hH h hs hf ξ
  dsimp only at he ⊢
  refine (bounded_test N ξ G _ hG).trans ?_
  linarith only [(abs_le.mp he).2]

end Lumen.ContinuousTime
end
