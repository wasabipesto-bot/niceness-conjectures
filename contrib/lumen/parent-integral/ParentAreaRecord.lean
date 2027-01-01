import ParentAreaCenter

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentArea
open Finset Real MeasureTheory Lumen.PolyTest Lumen.ProductTest Lumen.Parent
open Lumen.Saving Lumen.DigitCenter
open scoped BigOperators Classical
variable {P b m i d : ℕ} {N ξ c γ : ℝ} {u a : Idx} {φ : ℝ × ℝ → ℂ} {z : ℝ × ℝ}

open Lumen.Sampled

/-- C4.37 (5) with normalized Lebesgue integral over the actual half-open parent. -/
theorem five {U : ℤ × ℤ → ℂ} (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ)
    (hu : Shift.bounded (level b i c) N ξ U) :
    let m := splitIndex c i
    let R := level b i c
    let P := b^(m-1)
    ‖empirical N ξ (fun t => U (Shift.digits R t) *
        (φ (torus (curve R t)) - mean P φ (address P (torus (curve R t)))))‖ ≤
      ((64+36*π^2)+(32+40*π+36*π^2)+√(16*π^2+1024*π+837))*(b:ℝ)^(-(γ*i/2)) := by
  have hm := (split_gap hγ hgap hi).1
  have h0 : 0 < b := by omega
  simpa only [at_torus h0 hm ht] using Replacement.paired hb hc hγ hgap hi hid hdb hN ξ h ht hu

end Lumen.ParentArea
end
