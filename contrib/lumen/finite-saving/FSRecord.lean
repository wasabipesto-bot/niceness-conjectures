import FSBase

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Saving
open Finset Real Lumen.ShellEnergy Lumen.DyadicEnergy
open scoped BigOperators Classical
variable {b i d M D : ℕ} {X G R N w c γ : ℝ}

theorem record_scale (hb : 2 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hgap : 36*γ ≤ 1-4*c) (hi : 4 ≤ γ*i) :
    Scale ((b:ℝ)^(splitIndex c i)) ((b:ℝ)^(γ*i)) (level b i c)
      (cutoff b i c γ) (cells b i c γ) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact ⟨one_le_pow₀ h1,(large_G hb hi).1,large_level hb hc hc' hgap i,
    cutoff_eq hb i c γ,cells_eq hb i c γ⟩

theorem record_depth (hb : 2 ≤ b) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hgap : 36*γ ≤ 1-4*c) (hi : 4 ≤ γ*i) (hib : i ≤ b) :
    (depth (cells b i c γ):ℝ) ≤ (b:ℝ)^(γ*i) :=
  depth_bound hb hib (cells_le hb hc hγ hgap i) (large_G hb hi).2

theorem saving_eq (b : ℕ) (i : ℕ) (γ : ℝ) :
    1/((b:ℝ)^(γ*i))^10 = (b:ℝ)^(-10*γ*i) := by
  have hp : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  rw [one_div,← rpow_mul_natCast hp,← rpow_neg hp]
  congr 1
  push_cast
  ring

/-- A sufficient finite range, allowing equality in the scale separation. -/
theorem joint (hb : 2 ≤ b) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (hgap : 36*γ ≤ 1-4*c) (hi : 4 ≤ γ*i) (hid : i ≤ d) (hdb : d ≤ b)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ) :
    mass (cells b i c γ) (level b i c) N ξ (width (cells b i c γ))
      (frequencies (2*cutoff b i c γ)) ≤ (b:ℝ)^(-10*γ*i) := by
  have hc' : c ≤ 1 := by linarith only [hγ,hgap]
  exact (finite_saving (record_scale hb hc hc' hgap hi)
    (record_depth hb hc hγ hgap hi (hid.trans hdb))
    (sample_size hb hc hc' hγ hi hid hN) ξ).trans_eq (saving_eq b i γ)

/-- C4.37 (2) with constant one under the parameters of TRANSFER.md §1. -/
theorem equation_two (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ) :
    mass (cells b i c γ) (level b i c) N ξ (width (cells b i c γ))
      (frequencies (2*cutoff b i c γ)) ≤ (b:ℝ)^(-10*γ*i) := by
  have h1 := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  exact joint hb hc.le hγ.le (by linarith only [(lt_min_iff.mp hgap).2,hγ])
    (by linarith only [h1]) hid (hdb.trans (Nat.div_le_self _ _)) hN ξ

end Lumen.Saving
end
