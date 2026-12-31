import EPFactor

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Endpoint
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips
open scoped BigOperators Classical
variable {b d k m n : ℕ} {x y t u R δ s c γ N ξ : ℝ}

/-- A threshold for the endpoint loss alone. -/
def threshold (γ η : ℝ) : ℕ := ⌈(4+36*π^2/η)^(2/γ)⌉₊

theorem small {η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (h : threshold γ η ≤ b)
    (hd : 1 ≤ d) :
    9*π^2 * (4/(b:ℝ)^(γ/2))^d ≤ η := by
  have hp : 0 < 4+36*π^2/η := by positivity
  have hb := rpow_le_rpow (by positivity) (Nat.ceil_le.mp h) (show 0 ≤ γ/2 by positivity)
  rw [← rpow_mul hp.le,show 2/γ*(γ/2) = 1 by field_simp,rpow_one] at hb
  have ht : 0 ≤ 36*π^2/η := by positivity
  have hu := hp.trans_le hb
  have hq : 4/(b:ℝ)^(γ/2) ≤ 1 := (div_le_one hu).mpr (by linarith only [hb,ht])
  have h1 := pow_le_pow_of_le_one (by positivity) hq hd
  rw [pow_one] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 9*π^2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hu]
  have h2 := (div_le_iff₀ hη).mp
    (show 36*π^2/η ≤ (b:ℝ)^(γ/2) by linarith only [hb])
  linarith only [h2]

theorem uniform_loss {η : ℝ} (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hs : 2*(d:ℝ) ≤ s) (ξ : ℝ)
    (hn : 3*b ≤ 4*n) (A : ℝ → Prop) (hη : 0 < η) (h : threshold γ η ≤ b) :
    |chance N ξ A / normalizer b n d -
      chance N ξ (fun t => A t ∧ stable b d s t) / normalizer b n d| ≤ η := by
  have hi : 0 < ⌈(100:ℝ)/γ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  exact (normalized_loss hb hc hγ hgap hd hdb hN hs ξ hn A).trans (small hγ hη h (hi.trans_le hd))

end Lumen.Endpoint
end
