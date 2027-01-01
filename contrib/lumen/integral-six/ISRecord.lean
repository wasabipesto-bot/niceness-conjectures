import ISEnergy

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralSix
open Finset Real MeasureTheory Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Translate
open Lumen.Saving Lumen.ContinuousTime Lumen.ContinuousResponse Lumen.Translated Lumen.Parent
open scoped BigOperators Classical
variable {D H b i d : ℕ} {β N c γ : ℝ} {a : Freq → ℂ}

open Lumen.NearVertex Lumen.Smoothing Lumen.DigitCenter Lumen.Sampled
variable {φ : ℝ × ℝ → ℂ}

theorem prepared (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ) :
    let m := splitIndex c i
    let D := cutoff b i c γ
    let R := level b i c
    let β := R/N
    let H := steps ((b:ℝ)^(γ*i)) β
    let F := smooth (meshSize b m D) D (differenceTest b m φ)
    energy H β F ≤ upper b i γ ∧
      |realAvg N ξ (fun t => ‖meanShift H β F t (torus (curve R t))‖^2) - energy H β F| ≤
        (512*π+1)*(b:ℝ)^(-3*γ*i) := by
  obtain ⟨he,hs,hl,_,hu,hw,_⟩ := prepared_test hb hc hγ hgap hi hid hdb hN ξ h ht
  dsimp only
  rw [← he]
  exact ⟨weighted_energy hb hc hγ hgap hi hid hN hu hw,
    measured hb hc hγ hgap hi hid hdb hN hs hl ξ⟩

theorem test (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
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
      upper b i γ + (512*π+1)*(b:ℝ)^(-3*γ*i) := by
  obtain ⟨he,hc'⟩ := prepared hb hc hγ hgap hi hid hdb hN ξ h ht
  dsimp only
  refine (bounded_test N ξ U _ hU).trans ?_
  linarith only [he,(abs_le.mp hc').2]

end Lumen.IntegralSix
end
