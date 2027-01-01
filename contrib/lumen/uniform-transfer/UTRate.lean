import UTSum

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.UniformTransfer
open Finset Real Lumen.PolyTest Lumen.DigitCenter Lumen.Saving Lumen.NearVertex
open Lumen.CleanStep Lumen.Endpoint
open scoped BigOperators Classical
variable {b n i d k T : ℕ} {N ξ γ c s η : ℝ} {Z : Finset ℕ}

def startBase (γ : ℝ) := ⌈(16:ℝ)^(4/γ)⌉₊

theorem scale (hγ : 0 < γ) (h : startBase γ ≤ b) :
    (16:ℝ) ≤ (b:ℝ)^(γ/4) := by
  have e := rpow_le_rpow (by positivity) (Nat.ceil_le.mp h) (show 0 ≤ γ/4 by positivity)
  rwa [← rpow_mul (by norm_num : (0:ℝ) ≤ 16),show 4/γ*(γ/4) = 1 by field_simp,rpow_one] at e

theorem ratio_bounds (hb : 2 ≤ b) (hγ : 0 < γ) (h : startBase γ ≤ b) :
    0 ≤ ratio b γ ∧ ratio b γ ≤ 1/2 ∧ ratio b γ ≤ (b:ℝ)^(-(γ/4)) := by
  have he := scale hγ h
  have hp : 0 < (b:ℝ)^(γ/4) := by linarith
  have hq : ratio b γ ≤ 1/(b:ℝ)^(γ/4) := by
    rw [ratio,show γ/2 = γ/4 + γ/4 by ring, rpow_add (by exact_mod_cast (show 0 < b by omega) : 0 < (b:ℝ)),div_le_div_iff₀ (mul_pos hp hp) hp,one_mul]
    exact mul_le_mul_of_nonneg_right he hp.le
  rw [rpow_neg (Nat.cast_nonneg b),← one_div]
  exact ⟨by unfold ratio; positivity, hq.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),hq⟩

theorem rate (hb : 2 ≤ b) (hγ : 0 < γ) (h : startBase γ ≤ b)
    (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i) :
    ratio b γ ^ i ≤ 1/(b:ℝ)^25 := by
  obtain ⟨hq,_,he⟩ := ratio_bounds hb hγ h
  have hx := (div_le_iff₀ hγ).mp (Nat.ceil_le.mp hi)
  refine (pow_le_pow_left₀ hq he i).trans ?_
  rw [← rpow_mul_natCast (Nat.cast_nonneg _),one_div,← rpow_natCast,← rpow_neg (Nat.cast_nonneg _)]
  refine rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) ?_
  push_cast
  linarith only [hx]

end Lumen.UniformTransfer
end
