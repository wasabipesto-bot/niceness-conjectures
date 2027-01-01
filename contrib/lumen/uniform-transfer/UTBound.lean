import UTGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

def K : ℝ := 2*C + 9*π^2

theorem K_pos : 0 < K := by
  have := C_pos
  unfold K
  positivity

theorem defined (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hn : 3*b ≤ 4*(#Z)) :
    0 < #(window ξ N (1/2) (1/4)) ∧ ∀ j ≤ d, 0 < normalizer b (#Z) j := by
  have h8 := (Translated.record_params hb hc hγ hgap hd le_rfl hN).hn
  have hW := (Shift.end_cost (H:=0) (ε:=0) h8 ξ (by simp)).1
  exact ⟨Nat.cast_pos.mp hW,fun _ hj => lower hb hn (hj.trans hdb)⟩

/-- Both relative errors on the same sample with a depth-independent power bound. -/
theorem bound (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hz : Z ⊆ range b) (hn : 3*b ≤ 4*(#Z))
    (h : startBase γ ≤ b) :
    let T := ⌈(100:ℝ)/γ⌉₊
    let p := normalizer b (#Z)
    let a := A b T Z N ξ / p T
    |A b d Z N ξ / p d - a| ≤ K/(b:ℝ)^25 ∧
      ∀ s : ℝ, 2*(d:ℝ) ≤ s → |stableA b d Z N ξ s / p d - a| ≤ K/(b:ℝ)^25 := by
  have h₁ := (ordinary hb hc hγ hgap hd hdb hN ξ hz hn h).trans
    (mul_le_mul_of_nonneg_left (rate hb hγ h (Nat.le_succ _))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) C_pos.le))
  dsimp only
  constructor
  · refine h₁.trans ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 9*π^2))
      (by positivity)
  intro s hs
  have h₂ := (endpoint hb hc hγ hgap hd hdb hN ξ hn hs).trans
    (mul_le_mul_of_nonneg_left (rate hb hγ h hd) (by positivity))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  unfold K
  ring

end Lumen.UniformTransfer
end
