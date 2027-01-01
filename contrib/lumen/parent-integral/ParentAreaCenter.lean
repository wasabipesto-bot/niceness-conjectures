import ParentAreaIntegral

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentArea
open Finset Real MeasureTheory Lumen.PolyTest Lumen.ProductTest Lumen.Parent
open Lumen.Saving Lumen.DigitCenter
open scoped BigOperators Classical
variable {P b m i d : ℕ} {N ξ c γ : ℝ} {u a : Idx} {φ : ℝ × ℝ → ℂ} {z : ℝ × ℝ}

theorem contains (hp : 0 < P) (hz : InSquare z) : z ∈ tile P (address P z) := by
  have aux (x : ℝ) (hx : 0 ≤ x) :
      x ∈ side P ⌊(P:ℝ)*x⌋.toNat := by
    rw [mem_side hp,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  exact ⟨aux _ hz.1.1,aux _ hz.2.1⟩

theorem centered (hp : 0 < P) (hb : 0 < b) (hu : u ∈ nodes P) (ht : Flat (P*b) φ) :
    (∫ z in tile P u, DigitCenter.residual P b φ z) = 0 := by
  have hφ := parent_integrable hp hb hu ht
  have hf : volume (tile P u) ≠ ⊤ := by rw [area hp]; exact ENNReal.ofReal_ne_top
  have he : Set.EqOn (DigitCenter.residual P b φ) (fun z => φ z - mean P φ u) (tile P u) := by
    intro z hz
    rw [DigitCenter.residual,ite_eq_left (in_square hu hz),addressed hp hz,identification hp hb hu ht]
  have hn : (volume.real (tile P u):ℂ) ≠ 0 := by
    rw [real_area hp]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [setIntegral_congr_fun (measurable_tile _ _) he,
    integral_sub hφ (integrableOn_const hf),setIntegral_const,Complex.real_smul,mean,
    mul_div_cancel₀ _ hn,sub_self]

theorem at_torus (hb : 0 < b) (hm : 0 < m) (ht : Flat (b^m) φ) (v : ℝ × ℝ) :
    differenceTest b m φ (torus v) =
      φ (torus v) - mean (b^(m-1)) φ (address (b^(m-1)) (torus v)) := by
  have hp : 0 < b^(m-1) := by positivity
  have hz : InSquare (torus v) :=
    ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩⟩
  have he : b^(m-1)*b = b^m := by rw [← pow_succ,Nat.sub_add_cancel hm]
  have hflat : Flat (b^(m-1)*b) φ := by rw [he]; exact ht
  rw [differenceTest,DigitCenter.residual,ite_eq_left hz,identification hp hb (address_mem hp hz) hflat]

end Lumen.ParentArea
end
