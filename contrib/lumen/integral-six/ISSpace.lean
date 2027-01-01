import IMRecord
import CTRecord
import CRRecord
import TTSpectrum

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralSix
open Finset Real MeasureTheory Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Translate
open Lumen.Saving Lumen.ContinuousTime Lumen.ContinuousResponse Lumen.Translated Lumen.Parent
open scoped BigOperators Classical
variable {D H b i d : ℕ} {β N c γ : ℝ} {a : Freq → ℂ}

open Lumen.IntegralMean

def space (H : ℕ) (β : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) :=
  ∫ z in Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1, ‖meanShift H β F t z‖^2

def energy (H : ℕ) (β : ℝ) (F : ℝ × ℝ → ℂ) :=
  4 * ∫ t in Set.Ico (1/2:ℝ) (3/4), space H β F t

theorem inner_integrable (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    IntegrableOn (fun z => ‖meanShift H β (poly D a) t z‖^2) square := by
  have hi : IntegrableOn (powerTest H β (poly D a) t) square := by
    rw [power_poly]
    exact poly_integrable _ _
  exact hi.re

theorem inner_mean (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    space H β (poly D a) t = diagonal D H β t a := by
  have he : mean (powerTest H β (poly D a) t) = (diagonal D H β t a:ℂ) := by
    rw [power_poly,poly_mean,power_dc]
  unfold mean square powerTest at he
  simp only [integral_complex_ofReal,Complex.ofReal_inj] at he
  exact he

theorem outer_integrable (D H : ℕ) (β : ℝ) (a : Freq → ℂ) :
    IntegrableOn (space H β (poly D a)) (Set.Ico (1/2:ℝ) (3/4)) := by
  have he : space H β (poly D a) = fun t => diagonal D H β t a :=
    funext fun t => inner_mean D H β t a
  rw [he]
  exact (continuous_diagonal D H β a).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

theorem energy_eq (D H : ℕ) (β : ℝ) (a : Freq → ℂ) :
    energy H β (poly D a) = timeSpectrum D H β a := by
  unfold energy
  simp_rw [inner_mean]
  exact exchange D H β a

/-- C4.37 (6), both normalized integrals explicit. -/
theorem six (D H : ℕ) (β : ℝ) (a : Freq → ℂ) :
    4 * (∫ t in Set.Ico (1/2:ℝ) (3/4),
      ∫ z in Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1, ‖meanShift H β (poly D a) t z‖^2) =
    ∑ k ∈ box (D+1), ‖a k‖^2 * (4 * ∫ t in Set.Ico (1/2:ℝ) (3/4), ‖pulse H β t k‖^2) :=
  energy_eq D H β a

end Lumen.IntegralSix
end
