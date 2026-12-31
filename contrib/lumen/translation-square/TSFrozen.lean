import TSUnit

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translate
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.KL (wave wave_add unit_wave)
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {β t N ξ c γ : ℝ} {a : ℤ × ℤ → ℂ}

theorem observed_quarter (D H : ℕ) (β : ℝ) (a : Freq → ℂ) (R N ξ w : ℝ) (τ : ℕ → ℝ) :
    observed R N ξ w (fun j => poly (2*D) (unitCoeff D H β (τ j) a)) =
    observed R N ξ w (fun j => powerTest H β (poly D a) (τ j)) / 4 := by
  unfold observed
  simp_rw [unit_poly,div_eq_mul_inv]
  rw [← sum_mul]
  ring

theorem target_quarter (D H M : ℕ) (β : ℝ) (a : Freq → ℂ) (N ξ w : ℝ) (τ : ℕ → ℝ) :
    target M N ξ w (fun j => torusMean (poly (2*D) (unitCoeff D H β (τ j) a))) =
    target M N ξ w (fun j => (diagonal D H β (τ j) a:ℂ)) / 4 := by
  unfold target
  simp_rw [unit_mean,div_eq_mul_inv]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- Apply C4.81 with the time argument of the translation fixed separately
in each partition interval. The spatial argument still uses the observed point. -/
theorem frozen (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hH : 0 < H) (hf : Small (poly (cutoff b i c γ) a)) (β ξ : ℝ) (τ : ℕ → ℝ) :
    let D := cutoff b i c γ
    let M := cells b i c γ
    let w := width M
    ‖observed (level b i c) N ξ w (fun j => powerTest H β (poly D a) (τ j)) -
      target M N ξ w (fun j => (diagonal D H β (τ j) a:ℂ))‖ ≤ 4*(b:ℝ)^(-5*γ*i) := by
  have h := equation_four hb hc hγ hgap hi hid hdb hN
    (unit_family hH hf β (cells b i c γ) τ) ξ
  rw [observed_quarter,target_quarter,← sub_div,norm_div] at h
  dsimp only
  norm_num at h ⊢
  linarith only [h]

end Lumen.Translate
end
