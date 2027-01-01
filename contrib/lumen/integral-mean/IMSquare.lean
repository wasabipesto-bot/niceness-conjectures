import IMWave
import Mathlib.MeasureTheory.Integral.Prod

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.IntegralMean
open Finset Real MeasureTheory Lumen.PolyTest Lumen.Saving Lumen.ShellEnergy
open Lumen.KL (wave wave_add wave_int)
open scoped BigOperators Classical
variable {q L M i b d : ℕ} {N ξ c γ : ℝ} {p k : ℤ × ℤ}

def square : Set (ℝ × ℝ) := Set.Ico 0 1 ×ˢ Set.Ico 0 1

def mean (f : ℝ × ℝ → ℂ) : ℂ := ∫ z in square, f z

theorem area : volume square = 1 := by
  rw [square,Measure.volume_eq_prod,Measure.prod_prod]
  simp

theorem mode_pair (k : ℤ × ℤ) :
    mean (character k) = if k = (0,0) then 1 else 0 := by
  have e : character k = fun z => mode k.1 z.1 * mode k.2 z.2 := by
    funext z
    exact wave_add _ _
  rw [e,mean,square,Measure.volume_eq_prod,setIntegral_prod_mul,mode_integral,mode_integral]
  rcases k with ⟨u,v⟩
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu,hv]

theorem square_integrable {f : ℝ × ℝ → ℂ} (hf : Continuous f) : IntegrableOn f square := by
  have h := hf.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1))
  exact h.mono_set (fun _ hz =>
    ⟨Set.Ico_subset_Icc_self hz.1,Set.Ico_subset_Icc_self hz.2⟩)

theorem character_continuous (k : ℤ × ℤ) : Continuous (character k) := by
  unfold character wave
  fun_prop

theorem poly_integrable (L : ℕ) (a : ℤ × ℤ → ℂ) :
    IntegrableOn (poly L a) square := by
  apply square_integrable
  unfold poly
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (character_continuous k)

theorem poly_mean (L : ℕ) (a : ℤ × ℤ → ℂ) :
    mean (poly L a) = a (0,0) := by
  have h (k : ℤ × ℤ) (_ : k ∈ box (L+1)) :
      Integrable (fun z => a k * character k z) (volume.restrict square) :=
    square_integrable (continuous_const.mul (character_continuous k))
  simp only [mean,poly,integral_finsetSum _ h,integral_const_mul]
  change (∑ k ∈ box (L+1), a k * mean (character k)) = _
  simp [mode_pair,mul_ite,zero_in]

end Lumen.IntegralMean
end
