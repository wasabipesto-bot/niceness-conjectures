import GSChoice

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridSize
open Real
variable {p Q b s : ℕ} {δ α ε N : ℝ}

/-- Definitionally the density in #338. The subtraction takes place in ℕ. -/
def grid (b p s : ℕ) := (b:ℝ)^s / (↑((b-1)*p^(2*s) : ℕ) : ℝ)

theorem density_bound (hb : 2 ≤ b) (hp : 0 < p)
    (hf : (p:ℝ) ≤ (b:ℝ)^((1:ℝ)/8-ε)) (hs : 1 ≤ ε*s) :
    (b:ℝ)^(((3:ℝ)/4+ε)*s) ≤ grid b p s := by
  have h0 : 0 < (b:ℝ) := by positivity
  have h1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hd : 0 < (b-1)*p^(2*s) := Nat.mul_pos (by omega) (by positivity)
  have hD := mul_le_mul
    (show ((b-1:ℕ):ℝ) ≤ b by exact_mod_cast Nat.sub_le b 1)
    (pow_le_pow_left₀ (by positivity) hf (2*s)) (by positivity) h0.le
  rw [grid,le_div_iff₀ (by exact_mod_cast hd),Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (b:ℝ)^(((3:ℝ)/4+ε)*s))).trans ?_
  rw [← rpow_mul_natCast h0.le,← mul_assoc,← rpow_add_one h0.ne',← rpow_add h0,
    ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le h1
  push_cast
  linarith

theorem scales (hb : b = p*Q) (hb' : b = 10*s) (hδ : 0 < δ)
    (hq : (p:ℝ)^((7:ℝ)+δ) ≤ Q) (ht : depth δ ≤ s) :
    (b:ℝ)^((1-cut δ+6*rate δ)*s) ≤ (b:ℝ)^(((3:ℝ)/4+gap δ)*s) ∧
    (b:ℝ)^(((3:ℝ)/4+gap δ)*s) ≤ grid b p s := by
  obtain ⟨hc,hs⟩ := depth_cost hδ ht
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hb; omega)
  exact ⟨rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
    (mul_le_mul_of_nonneg_right (params hδ).2.2.2.le (by positivity)),
    density_bound (by omega) hp (factor hp hb hδ hq) (by linarith)⟩

end Lumen.GridSize
end
