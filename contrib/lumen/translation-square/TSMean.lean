import TSSquare

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Translate
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.KL (wave wave_add unit_wave)
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {β t N ξ c γ : ℝ} {a : ℤ × ℤ → ℂ}

theorem square_zero (D : ℕ) (a : Freq → ℂ) :
    squareCoeff D a (0,0) = ((∑ k ∈ box (D+1), ‖a k‖^2 : ℝ):ℂ) := by
  rw [squareCoeff,Complex.ofReal_sum]
  have eqv (p : Freq × Freq) : gap p = (0,0) ↔ p.1 = p.2 := sub_eq_zero
  refine sum_bij' (fun p _ => p.1) (fun k _ => (k,k)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro k hk
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hk,hk⟩,(eqv _).mpr rfl⟩
  · rintro ⟨u,v⟩ hp
    have h : u = v := (eqv _).mp (mem_filter.mp hp).2
    simp [h]
  · intro p hp
    rw [← (eqv p).mp (mem_filter.mp hp).2,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def diagonal (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :=
  ∑ k ∈ box (D+1), ‖a k‖^2 * ‖pulse H β t k‖^2

def powerTest (H : ℕ) (β : ℝ) (F : ℝ × ℝ → ℂ) (t : ℝ) (z : ℝ × ℝ) : ℂ :=
  ↑(‖meanShift H β F t z‖^2)

theorem power_poly (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    powerTest H β (poly D a) t = poly (2*D) (squareCoeff D (shifted H β t a)) := by
  funext z
  rw [powerTest,expansion,square_poly]

theorem power_dc (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    squareCoeff D (shifted H β t a) (0,0) = (diagonal D H β t a:ℂ) := by
  simp only [square_zero,shifted,norm_mul,mul_pow,diagonal]

theorem torus_mean (D H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    torusMean (powerTest H β (poly D a) t) = (diagonal D H β t a:ℂ) := by
  rw [power_poly,mean_poly,power_dc]

theorem grid_mean {q : ℕ} (hq : 2*D < q) (H : ℕ) (β t : ℝ) (a : Freq → ℂ) :
    quadrature q (powerTest H β (poly D a) t) = (diagonal D H β t a:ℂ) := by
  have hp : 0 < q := by omega
  have he : diagonal D H β t a = ∑ k ∈ box (D+1), ‖shifted H β t a k‖^2 := by
    simp only [shifted,norm_mul,mul_pow,diagonal]
  rw [quadrature,he]
  simp only [powerTest,expansion]
  rw [← Complex.ofReal_sum,parseval hq,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne'))]

end Lumen.Translate
end
