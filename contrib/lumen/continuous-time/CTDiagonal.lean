import CTIntegral

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ContinuousTime
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ}

open MeasureTheory

def timeSpectrum (D H : ℕ) (β : ℝ) (a : Freq → ℂ) :=
  ∑ k ∈ box (D+1), ‖a k‖^2 * uniform (fun t => ‖pulse H β t k‖^2)

theorem continuous_pulse (H : ℕ) (β : ℝ) (k : Freq) :
    Continuous (fun t => ‖pulse H β t k‖^2) := by
  unfold pulse Fejer.block KL.wave Translate.slope
  fun_prop

theorem continuous_diagonal (D H : ℕ) (β : ℝ) (a : Freq → ℂ) :
    Continuous (fun t => diagonal D H β t a) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pulse H β k)

theorem exchange (D H : ℕ) (β : ℝ) (a : Freq → ℂ) :
    uniform (fun t => diagonal D H β t a) = timeSpectrum D H β a := by
  have hi (k : Freq) (_ : k ∈ box (D+1)) :
      IntegrableOn (fun t => ‖a k‖^2 * ‖pulse H β t k‖^2) (Set.Ico (1/2:ℝ) (3/4)) :=
    (continuous_const.mul (continuous_pulse H β k)).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  unfold uniform diagonal timeSpectrum
  rw [integral_finsetSum _ hi,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,uniform]
  ring

theorem unfreeze (g : Grid M R N w) (hH : 0 < H) (hs : Small (poly D a))
    (hf : Regular D (poly D a)) (β : ℝ) :
    |(∑ j ∈ range M, 4*w*diagonal D H β (center w j) a) -
      uniform (fun t => diagonal D H β t a)| ≤ Sampled.cost D H β (w/2) := by
  refine midpoint g (continuous_diagonal D H β a) ?_
  intro t ht u hu htu
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
    diagonal_change hH hs hf ht hu htu β

theorem from_target (g : Grid M R N w) (hH : 0 < H) (hs : Small (poly D a))
    (hf : Regular D (poly D a)) (β ξ : ℝ) :
    ‖target M N ξ w (fun j => (diagonal D H β (center w j) a:ℂ)) -
      (timeSpectrum D H β a:ℂ)‖ ≤ 16/(N*w) + Sampled.cost D H β (w/2) := by
  let v := fun j => diagonal D H β (center w j) a
  have he : target M N ξ w (fun j => (v j:ℂ)) =
      ((∑ j ∈ range M, weight ξ N w j * v j : ℝ):ℂ) := by
    simp only [target,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← exchange]
  exact (abs_sub_le _ (∑ j ∈ range M, 4*w*v j) _).trans
    (add_le_add (replace_weights g ξ v (fun _ _ => diagonal_abs hH hs β _))
      (unfreeze g hH hs hf β))

end Lumen.ContinuousTime
end
