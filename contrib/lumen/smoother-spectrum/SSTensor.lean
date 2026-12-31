import SSLine

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Spectrum
open Finset Real Lumen.Fejer Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {q D : ℕ} {n : ℤ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

def multiplier (D : ℕ) (k : ℤ × ℤ) := tent D k.1 * tent D k.2

theorem split_phase (k : ℤ × ℤ) (z u : ℝ × ℝ) :
    wave (k.1*(z.1-u.1)) * wave (k.2*(z.2-u.2)) =
      character k z * conj (character k u) := by
  rw [← wave_add,character,character,cross]
  congr 1
  ring

theorem tensor_expand (q D : ℕ) (z : ℝ × ℝ) (j : ℕ × ℕ) :
    (tensor q D z j:ℂ) = (∑ k ∈ box (D+1), (multiplier D k:ℂ) *
      (character k z * conj (character k (point q j)))) / (q:ℂ)^2 := by
  rw [tensor,Complex.ofReal_mul,complex_weight,complex_weight,div_mul_div_comm,
    ← sq,sum_mul_sum,box_eq,sum_product]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← split_phase,multiplier,Complex.ofReal_mul,point]
  dsimp only
  ring

theorem multiplier_bounds (D : ℕ) (k : ℤ × ℤ) :
    0 ≤ multiplier D k ∧ multiplier D k ≤ 1 := by
  obtain ⟨h1,h2⟩ := tent_bounds D k.1
  obtain ⟨h3,h4⟩ := tent_bounds D k.2
  exact ⟨mul_nonneg h1 h3,(mul_le_of_le_one_right h1 h4).trans h2⟩

theorem multiplier_dc (hd : 0 < D) : multiplier D (0,0) = 1 := by
  simp [multiplier,tent_dc hd]

theorem multiplier_edge (hk : D ≤ k.1.natAbs ∨ D ≤ k.2.natAbs) :
    multiplier D k = 0 := by
  unfold multiplier
  rcases hk with h|h
  · rw [tent_end h,zero_mul]
  · rw [tent_end h,mul_zero]

end Lumen.Spectrum
end
