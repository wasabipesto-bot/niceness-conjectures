import SMTail

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

def meshSize (b m D : ℕ) := (2*D+1)*b^m

theorem compatible (hb : 2 ≤ b) (m D : ℕ) :
    b^m ∣ meshSize b m D ∧ 2*D < meshSize b m D := by
  have hp : 0 < b := by omega
  exact ⟨dvd_mul_left _ _,Nat.le_mul_of_pos_right _ (by positivity)⟩

theorem cutoff_width (hb : 2 ≤ b) (i : ℕ) (c γ : ℝ) :
    (b:ℝ)^(γ*i/2) ≤
      (Saving.cutoff b i c γ:ℝ) * (b:ℝ)^(-(Saving.splitIndex c i:ℝ)-γ*i/2) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  unfold Saving.cutoff
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  rw [← rpow_add hp,show (Saving.splitIndex c i:ℝ) + γ*i +
    (-(Saving.splitIndex c i:ℝ)-γ*i/2) = γ*i/2 by ring]

theorem record_kernel (hb : 2 ≤ b) (i : ℕ) (c γ : ℝ) (hq : Saving.cutoff b i c γ ≤ q)
    (x y : ℝ) :
    let D := Saving.cutoff b i c γ
    let ρ := (b:ℝ)^(-(Saving.splitIndex c i:ℝ)-γ*i/2)
    (∀ j, 0 ≤ weight q D x j) ∧
    (∑ j ∈ range q, weight q D x j) = 1 ∧
    (∑ j ∈ range q, |weight q D x j-weight q D y j|) ≤ 4*π*D*|x-y| ∧
    (∑ j ∈ outside q x ρ, weight q D x j) ≤ 8*(b:ℝ)^(-(γ*i/2)) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hd : 0 < Saving.cutoff b i c γ := Nat.ceil_pos.mpr (by positivity)
  dsimp only
  refine ⟨fun j => nonnegative _ _ _ _,mass_one hd hq x,translation hd hq x y,
    (tail hd hq (by positivity) x).trans ?_⟩
  rw [rpow_neg hp.le,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (cutoff_width hb i c γ)

end Lumen.Smoothing
end
