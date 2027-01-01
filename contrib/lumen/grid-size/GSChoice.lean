import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridSize
open Real
variable {p Q b s : ℕ} {δ α ε N : ℝ}

def gap (δ : ℝ) := 1/8 - 1/(8+δ)
def cut (δ : ℝ) := 1/4 - gap δ/2
def rate (δ : ℝ) := gap δ/100
def depth (δ : ℝ) := ⌈(100:ℝ)/rate δ⌉₊

theorem gap_bounds (hδ : 0 < δ) : 0 < gap δ ∧ gap δ < 1/8 :=
  ⟨sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) (by linarith)),
   sub_lt_self _ (by positivity)⟩

theorem params (hδ : 0 < δ) :
    0 < cut δ ∧ 0 < rate δ ∧ 100*rate δ < min (cut δ) (1-4*cut δ) ∧
    1-cut δ+6*rate δ < 3/4+gap δ := by
  obtain ⟨he,he'⟩ := gap_bounds hδ
  unfold rate cut
  rw [lt_min_iff]
  exact ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,by linarith⟩

theorem depth_cost (hδ : 0 < δ) (ht : depth δ ≤ s) :
    10000 ≤ gap δ * s ∧ 64 ≤ s := by
  have h := (div_le_iff₀ (params hδ).2.1).mp (Nat.ceil_le.mp ht)
  unfold rate at h
  have hx : 10000 ≤ gap δ * s := by linarith
  have hy := mul_le_mul_of_nonneg_right (gap_bounds hδ).2.le (Nat.cast_nonneg (α:=ℝ) s)
  exact ⟨hx,by exact_mod_cast (show (64:ℝ) ≤ s by linarith)⟩

theorem factor (hp : 0 < p) (hb : b = p*Q) (hδ : 0 < δ)
    (hq : (p:ℝ)^((7:ℝ)+δ) ≤ Q) :
    (p:ℝ) ≤ (b:ℝ)^((1:ℝ)/8 - gap δ) := by
  have he : (1:ℝ)/8-gap δ = (8+δ)⁻¹ := by unfold gap; rw [sub_sub_cancel,one_div]
  rw [he,le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
    show (8:ℝ)+δ = 1+(7+δ) by ring,rpow_add (by positivity : (0:ℝ) < p),
    rpow_one,hb,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end Lumen.GridSize
end
