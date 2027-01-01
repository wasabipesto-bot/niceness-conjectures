import UTBound

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

def baseFor (γ η : ℝ) : ℕ :=
  max 2 (max (startBase γ) ⌈(2*K/η)^((1:ℝ)/25)⌉₊)

theorem threshold_bound (hη : 0 < η) (h : baseFor γ η ≤ b) :
    2 ≤ b ∧ startBase γ ≤ b ∧ K/(b:ℝ)^25 < η := by
  obtain ⟨hb,hh⟩ := max_le_iff.mp h
  obtain ⟨hg,hk⟩ := max_le_iff.mp hh
  refine ⟨hb,hg,?_⟩
  have hp := K_pos
  have he := pow_le_pow_left₀ (by positivity) (Nat.ceil_le.mp hk) 25
  rw [← rpow_mul_natCast (by positivity : 0 ≤ 2*K/η),
    show (1:ℝ)/25*((25:ℕ):ℝ) = 1 by norm_num,rpow_one,div_le_iff₀ hη] at he
  rw [div_lt_iff₀ (by positivity : 0 < (b:ℝ)^25)]
  linarith only [he,hp]

/-- C4.37 (1) with a common explicit threshold for all other parameters. -/
theorem uniform (hc : 0 < c) (hγ : 0 < γ) (hgap : 100*γ < min c (1-4*c))
    (hη : 0 < η) (h : baseFor γ η ≤ b)
    (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d) (hdb : d ≤ b/10)
    (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hz : Z ⊆ range b) (hn : 3*b ≤ 4*(#Z)) :
    let T := ⌈(100:ℝ)/γ⌉₊
    let p := normalizer b (#Z)
    let a := A b T Z N ξ / p T
    |A b d Z N ξ / p d - a| < η ∧
      ∀ s : ℝ, 2*(d:ℝ) ≤ s → |stableA b d Z N ξ s / p d - a| < η := by
  obtain ⟨hb,hg,he⟩ := threshold_bound hη h
  obtain ⟨h₁,h₂⟩ := bound hb hc hγ hgap hd hdb hN ξ hz hn hg
  exact ⟨h₁.trans_lt he,fun s hs => (h₂ s hs).trans_lt he⟩

end Lumen.UniformTransfer
end
