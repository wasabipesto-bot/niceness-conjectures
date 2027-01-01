import UTNorm
import UTEvent
import UTRate

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

def A (b i : ℕ) (Z : Finset ℕ) (N ξ : ℝ) := chance N ξ (event b i Z)

def stableA (b i : ℕ) (Z : Finset ℕ) (N ξ s : ℝ) :=
  chance N ξ (fun t => event b i Z t ∧ stable b i s t)

theorem ratio_identity (hb : 2 ≤ b) (hn : 3*b ≤ 4*n) (hib : i ≤ b/10) :
    normalizer b n (i+1) / normalizer b n i = factor b n i := by
  rw [next_mass,mul_div_cancel_right₀ _ (lower hb hn hib).ne']

theorem ordinary (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hz : Z ⊆ range b) (hn : 3*b ≤ 4*(#Z))
    (h : startBase γ ≤ b) :
    |A b d Z N ξ / normalizer b (#Z) d -
      A b ⌈(100:ℝ)/γ⌉₊ Z N ξ / normalizer b (#Z) ⌈(100:ℝ)/γ⌉₊| ≤
      2*C * ratio b γ ^ (⌈(100:ℝ)/γ⌉₊+1) := by
  let : NeZero b := ⟨by omega⟩
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨hq,hs,_⟩ := ratio_bounds hb hγ h
  have h₀ := accumulate (fun i => A b i Z N ξ / normalizer b (#Z) i) hq hs hd
  refine (le_add_of_nonneg_right (show 0 ≤ 2*C*ratio b γ^(d+1) from
    mul_nonneg (mul_nonneg (by norm_num) C_pos.le) (pow_nonneg hq _))).trans (h₀ ?_)
  intro i hi hid
  unfold A
  rw [← prob_eq hp,← prob_eq hp]
  exact relative hb hc hγ hgap hi.le hid hdb hN ξ hz hn

theorem endpoint (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hd : ⌈(100:ℝ)/γ⌉₊ ≤ d)
    (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N) (ξ : ℝ)
    (hn : 3*b ≤ 4*(#Z))
    (hs : 2*(d:ℝ) ≤ s) :
    |stableA b d Z N ξ s / normalizer b (#Z) d -
      A b d Z N ξ / normalizer b (#Z) d| ≤ 9*π^2 * ratio b γ ^ d := by
  rw [abs_sub_comm]
  refine (normalized_loss hb hc hγ hgap hd hdb hN hs ξ hn (event b d Z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 16) (by positivity)) d) (by positivity)

end Lumen.UniformTransfer
end
