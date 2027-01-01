import ISSpace

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralSix
open Finset Real MeasureTheory Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Translate
open Lumen.Saving Lumen.ContinuousTime Lumen.ContinuousResponse Lumen.Translated Lumen.Parent
open scoped BigOperators Classical
variable {D H b i d : ℕ} {β N c γ : ℝ} {a : Freq → ℂ}

theorem unit_response (hH : 0 < H) (β : ℝ) (k : Freq) :
    continuousPower H β k ≤ 1 := by
  apply ContinuousResponse.transfer (n:=1) (by decide) (continuous_pulse H β k)
  exact fun ξ _ => Sampled.response_le hH _ ξ β k

def upper (b i : ℕ) (γ : ℝ) :=
  16*π^2*(b:ℝ)^(-10*γ*i) + 3*(b:ℝ)^(-4*γ*i)

theorem weighted_energy (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : (∑ k ∈ box (cutoff b i c γ+1), ‖a k‖^2) ≤ 1)
    (hu : (∑ k ∈ box (radius b (splitIndex c i)+1), ‖a k‖^2) ≤ 16*π^2*(b:ℝ)^(-10*γ*i)) :
    let G := (b:ℝ)^(γ*i)
    let β := level b i c / N
    energy (steps G β) β (poly (cutoff b i c γ) a) ≤ upper b i γ := by
  have hH := (step_size (record_params hb hc hγ hgap hi hid hN)).1
  dsimp only
  rw [energy_eq]
  exact split_sum _ _ _ (by positivity : (0:ℝ) ≤ 3*(b:ℝ)^(-4*γ*i)) hs hu
    (unit_response hH (level b i c / N))
    (fun _ _ hk => ContinuousResponse.high hb hc hγ hgap hi hid hN hk)

theorem measured (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : Small (poly (cutoff b i c γ) a))
    (hf : Sampled.Regular (cutoff b i c γ) (poly (cutoff b i c γ) a)) (ξ : ℝ) :
    let D := cutoff b i c γ
    let R := level b i c
    let β := R/N
    let H := steps ((b:ℝ)^(γ*i)) β
    |Sampled.realAvg N ξ (fun t => ‖meanShift H β (poly D a) t (torus (curve R t))‖^2) -
      energy H β (poly D a)| ≤ (512*π+1)*(b:ℝ)^(-3*γ*i) := by
  obtain ⟨hH,hβ⟩ := step_size (record_params hb hc hγ hgap hi hid hN)
  rw [← rpow_neg (Nat.cast_nonneg b)] at hβ
  dsimp only
  rw [energy_eq]
  exact time_mean hb hc hγ hgap hi hid hdb hN hH hβ hs hf ξ

end Lumen.IntegralSix
end
