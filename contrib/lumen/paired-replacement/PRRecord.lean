import PRLoss

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Replacement
open Real Lumen.PolyTest Lumen.ProductTest Lumen.Saving Lumen.DigitCenter
open Lumen.Sampled Lumen.Translated Lumen.NearVertex
open scoped Classical
variable {b i d : ℕ} {N c γ : ℝ} {U : ℤ × ℤ → ℂ} {φ : ℝ × ℝ → ℂ}

/-- C4.37 (5), with the parent average evaluated on the b² child corners. -/
theorem paired (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (h : UnitTest φ) (ht : Flat (b^splitIndex c i) φ)
    (hu : Shift.bounded (level b i c) N ξ U) :
    let m := splitIndex c i
    let R := level b i c
    ‖empirical N ξ (fun t => U (Shift.digits R t) * differenceTest b m φ (torus (curve R t)))‖ ≤
      ((64+36*π^2)+(32+40*π+36*π^2)+√(16*π^2+1024*π+837))*(b:ℝ)^(-(γ*i/2)) := by
  let u := fun t => U (Shift.digits (level b i c) t)
  obtain ⟨he,hs,hl,_,_,_,hemp⟩ := prepared_test hb hc hγ hgap hi hid hdb hN ξ h ht
  have hp := record_params hb hc hγ hgap hi hid hN
  obtain ⟨hH,hβ⟩ := step_size hp
  rw [abs_of_pos hp.hb,← rpow_neg (Nat.cast_nonneg b)] at hβ
  have h₁ := hemp (fun j => u (sample ξ N j)) hu
  have h₂ := Shift.translation hb hc hγ hgap hi hid hdb hN ξ hH hβ hs hl hu
  have h₃ := translated_test hb hc hγ hgap hi hid hdb hN ξ h ht u hu
  dsimp only at h₃
  rw [← he,show (-3:ℝ)*γ*i = -3*(γ*i) by ring] at h₃
  exact Replacement.combine (by exact_mod_cast (show 1 ≤ b by omega))
    (by positivity) (by positivity) (by positivity) h₁ h₂ h₃

end Lumen.Replacement
end
