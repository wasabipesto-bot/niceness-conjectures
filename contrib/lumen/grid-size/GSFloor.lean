import GSScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridSize
open Real
variable {p Q b s : ℕ} {δ α ε N : ℝ}

theorem large (hb : 64 ≤ b) (he : 0 < ε)
    (hg : (b:ℝ)^(((3:ℝ)/4+ε)*s) ≤ N) : (8:ℝ)^s ≤ N := by
  have hx : (8:ℝ) ≤ (b:ℝ)^((1:ℝ)/2) := by
    rw [one_div,le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num)]
    norm_num
    exact_mod_cast hb
  refine (pow_le_pow_left₀ (by norm_num) hx s).trans (le_trans ?_ hg)
  rw [← rpow_mul_natCast (by positivity : (0:ℝ) ≤ b)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem payment (hs : ⌈(8:ℝ)/α⌉₊ ≤ s) (hα : 0 < α) (hN : (8:ℝ)^s ≤ N) :
    8*4^s ≤ α*N := by
  have h := (div_le_iff₀ hα).mp (Nat.ceil_le.mp hs)
  have hl : (s:ℝ) ≤ (2:ℝ)^s := by exact_mod_cast (Nat.lt_two_pow_self (n:=s)).le
  calc
    _ ≤ (s*α)*4^s := mul_le_mul_of_nonneg_right h (by positivity)
    _ = α*(s*4^s) := by ring
    _ ≤ α*(2^s*4^s) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl (by positivity)) hα.le
    _ ≤ α*N := mul_le_mul_of_nonneg_left (by rw [← mul_pow]; norm_num; exact hN) hα.le

def rows (α N : ℝ) (s : ℕ) := ⌊α*N/(8*4^s)⌋₊

theorem floor_bound (h : 8*4^s ≤ α*N) :
    0 < rows α N s ∧ α*N/(16*4^s) ≤ (rows α N s:ℝ) := by
  have hp : 0 < rows α N s := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr h)
  have h1 : (1:ℝ) ≤ rows α N s := by exact_mod_cast hp
  have h2 : α*N/(8*4^s) < (rows α N s:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨hp,?_⟩
  rw [show α*N/(16*4^s) = α*N/(8*4^s)/2 by ring]
  linarith

end Lumen.GridSize
end
