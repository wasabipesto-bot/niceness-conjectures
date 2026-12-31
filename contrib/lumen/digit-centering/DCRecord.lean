import DCMesh

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DigitCenter
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.Parent Lumen.Smoothing
open scoped BigOperators Classical ComplexConjugate
variable {P b r m D : ℕ} {φ : ℝ × ℝ → ℂ} {u a j : Idx}

open Lumen.NearVertex Lumen.Saving Lumen.Strips
variable {i d : ℕ} {c γ N : ℝ}

theorem split_gap (hγ : 0 < γ) (hgap : 100*γ < min c (1-4*c))
    (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i) :
    0 < splitIndex c i ∧ 2 - 4*(splitIndex c i:ℝ)/3 ≤ -10*γ*i := by
  have h1 := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  have h2 := mul_le_mul_of_nonneg_right (lt_min_iff.mp hgap).1.le (Nat.cast_nonneg i)
  have h3 := split_upper c i
  have h4 : 0 < (splitIndex c i:ℝ) := by linarith only [h1,h2,h3]
  exact ⟨by exact_mod_cast h4,by linarith only [h1,h2,h3]⟩

/-- A single polynomial for the centered digit test on the original shifted sample. -/
theorem prepared_test (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ) :
    let m := splitIndex c i
    let D := cutoff b i c γ
    let f := differenceTest b m φ
    let q := meshSize b m D
    let a := coeff q D f
    let F := poly D a
    let W := window ξ N (1/2) (1/4)
    let Z := points (level b i c) N ξ
    F = smooth q D f ∧ Small F ∧
    (∀ z w, ‖F z - F w‖ ≤ 8*π*D*(|z.1-w.1|+|z.2-w.2|)) ∧
    a (0,0) = 0 ∧ (∑ k ∈ box (D+1), ‖a k‖^2) ≤ 1 ∧
    (∑ k ∈ box (radius b m+1), ‖a k‖^2) ≤ 16*π^2*(b:ℝ)^(-10*γ*i) ∧
    ∀ G : ℤ → ℂ, (∀ j ∈ W, ‖G j‖ ≤ 1) →
      ‖test W Z G F - test W Z G f‖ ≤ (64+36*π^2)*(b:ℝ)^(-(γ*i/2)) := by
  obtain ⟨hm,hpow⟩ := split_gap hγ hgap hi
  have h0 : 0 < b := by omega
  have hd : 0 < cutoff b i c γ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨hs,hflat,_,_⟩ := prepare hb hm (cutoff b i c γ) h ht
  obtain ⟨hz,he,hl⟩ := spectral hb hm hd h ht
  obtain ⟨_,_,hsup,hlip,herr⟩ := product_smoothing hb hc hγ hgap hi hid hdb hN ξ hs hflat
  dsimp only
  rw [← as_poly]
  refine ⟨rfl,hsup,hlip,hz,he,hl.trans ?_,herr⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ b by omega)) hpow) (by positivity)

end Lumen.DigitCenter
end
