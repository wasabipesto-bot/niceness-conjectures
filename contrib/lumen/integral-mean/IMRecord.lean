import IMGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralMean
open Finset Real MeasureTheory Lumen.PolyTest Lumen.Saving Lumen.ShellEnergy
open Lumen.KL (wave wave_add wave_int)
open scoped BigOperators Classical
variable {q L M i b d : ℕ} {N ξ c γ : ℝ} {p k : ℤ × ℤ}

theorem grid_limit (L : ℕ) (a : ℤ × ℤ → ℂ) :
    Filter.Tendsto (fun q => quadrature q (poly L a)) Filter.atTop (nhds (mean (poly L a))) := by
  refine tendsto_const_nhds.congr' ?_
  exact (Filter.eventually_gt_atTop L).mono fun q hq => (grid_exact hq a).symm

theorem identification (L : ℕ) (a : ℤ × ℤ → ℂ) :
    torusMean (poly L a) = ∫ z in Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1, poly L a z :=
  (grid_limit L a).limUnder_eq

/-- Display (4) for the normalized area integral with the actual sample weights. -/
theorem integral_four {A : ℕ → ℤ × ℤ → ℂ} (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hA : Bounded (cells b i c γ) (2*cutoff b i c γ) A) (ξ : ℝ) :
    ‖observed (level b i c) N ξ (width (cells b i c γ))
          (fun j => poly (2*cutoff b i c γ) (A j)) -
      target (cells b i c γ) N ξ (width (cells b i c γ))
          (fun j => ∫ z in Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1,
            poly (2*cutoff b i c γ) (A j) z)‖ ≤ (b:ℝ)^(-5*γ*i) := by
  simpa only [identification] using equation_four hb hc hγ hgap hi hid hdb hN hA ξ

end Lumen.IntegralMean
end
