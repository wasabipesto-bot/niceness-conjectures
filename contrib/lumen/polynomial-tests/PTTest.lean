import PTGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PolyTest
open Finset Real Lumen.NearVertex Lumen.Intervals
open Lumen.ShellEnergy Lumen.DyadicEnergy Lumen.Saving
open Lumen.KL (wave wave_add wave_int unit_wave phase)
open scoped BigOperators Classical ComplexConjugate
variable {q L M i b d : ℕ} {R N w ξ c γ : ℝ} {p k : ℤ × ℤ}

variable {A : ℕ → ℤ × ℤ → ℂ}

theorem record_grid (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i) (hid : i ≤ d)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) :
    Grid (cells b i c γ) (level b i c) N (width (cells b i c γ)) := by
  have h1 := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  have h2 : 4 ≤ γ*i := by linarith only [h1]
  have h3 : 36*γ ≤ 1-4*c := by linarith only [(lt_min_iff.mp hgap).2,hγ]
  have h4 : c ≤ 1 := by linarith only [h3,hγ]
  exact (record_scale hb hc.le h4 h3 h2).grid (sample_size hb hc.le h4 hγ.le h2 hid hN)

/-- TRANSFER.md §2.4 (4), using uniform Riemann sums for the normalized mean. -/
theorem equation_four (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hA : Bounded (cells b i c γ) (2*cutoff b i c γ) A) (ξ : ℝ) :
    ‖observed (level b i c) N ξ (width (cells b i c γ))
          (fun j => poly (2*cutoff b i c γ) (A j)) -
      target (cells b i c γ) N ξ (width (cells b i c γ))
          (fun j => torusMean (poly (2*cutoff b i c γ) (A j)))‖ ≤ (b:ℝ)^(-5*γ*i) := by
  have h := (discrepancy (record_grid hb hc hγ hgap hi hid hN) hA ξ).trans
    (equation_two hb hc hγ hgap hi hid hdb hN ξ)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg b) _)
    (by decide : 2 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b),
    show (-5:ℝ)*γ*i*↑(2:ℕ) = -10*γ*i by push_cast; ring]
  exact h

end Lumen.PolyTest
end
