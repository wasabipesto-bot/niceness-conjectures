import TTSpectrum

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translated
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing Lumen.DigitCenter Lumen.Saving
open scoped BigOperators Classical
variable {b i d D M H : ℕ} {c γ N ξ X G R K β : ℝ} {k : ℤ × ℤ}

open Lumen.NearVertex Lumen.Sampled Lumen.Translate

variable {φ : ℝ × ℝ → ℂ}

/-- Both the sampled spectral estimate and the unweighted translated square. -/
theorem translated_square (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ) :
    let m := splitIndex c i
    let D := cutoff b i c γ
    let R := level b i c
    let β := R/N
    let H := steps ((b:ℝ)^(γ*i)) β
    let f := differenceTest b m φ
    let q := meshSize b m D
    spectrum D H N ξ β (coeff q D f) ≤ (16*π^2+833)*(b:ℝ)^(-3*γ*i) ∧
    realAvg N ξ (fun t => ‖meanShift H β (smooth q D f) t (torus (curve R t))‖^2) ≤
      (16*π^2+1024*π+837)*(b:ℝ)^(-3*γ*i) := by
  obtain ⟨he,hs,hl,_,hu,hw,_⟩ := prepared_test hb hc hγ hgap hi hid hdb hN ξ h ht
  have hsum := weighted hb hc hγ hgap hi hid hN hu hw ξ
  obtain ⟨hH,hβ⟩ := step_size (record_params hb hc hγ hgap hi hid hN)
  rw [← rpow_neg (Nat.cast_nonneg b)] at hβ
  have hr := on_sample hb hc hγ hgap hi hid hdb hN hH hβ hs hl ξ
  refine ⟨hsum,?_⟩
  dsimp only at hr hsum ⊢
  rw [← he]
  linarith only [hsum,(abs_le.mp hr).2]

theorem translated_test (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ)
    (U : ℝ → ℂ) (hU : ∀ j ∈ window ξ N (1/2) (1/4), ‖U (sample ξ N j)‖ ≤ 1) :
    let m := splitIndex c i
    let D := cutoff b i c γ
    let R := level b i c
    let β := R/N
    let H := steps ((b:ℝ)^(γ*i)) β
    let F := smooth (meshSize b m D) D (differenceTest b m φ)
    ‖empirical N ξ (fun t => U t * meanShift H β F t (torus (curve R t)))‖^2 ≤
      (16*π^2+1024*π+837)*(b:ℝ)^(-3*γ*i) := by
  exact (bounded_test N ξ U _ hU).trans
    (translated_square hb hc hγ hgap hi hid hdb hN ξ h ht).2

end Lumen.Translated
end
