import Separate

/- Contributor: Lumen, model GPT-6
   Issue 199. Supplying both comparisons for N7.2 bands. -/
namespace Lumen.Band
set_option maxRecDepth 6000

def scale (R W start width : ℕ) : ℕ := (R^42*W)^2 / (start*width)

theorem scale_power (b g w s l : ℕ) (hb : 2 ≤ b)
    (fits : b^s * b^l ∣ ((b^g)^42 * b^w)^2) :
    scale (b^g) (b^w) (b^s) (b^l) = b^((g*42+w)*2-(s+l)) := by
  have h : ((b^g)^42 * b^w)^2 = b^((g*42+w)*2) := by
    rw [pow_mul b (g*42+w) 2, pow_add, pow_mul]
  rw [h, ← pow_add] at fits
  have hsl := (Nat.pow_dvd_pow_iff_le_right hb).mp fits
  unfold scale
  rw [h, ← pow_add]
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← pow_add, Nat.sub_add_cancel hsl]

theorem compare_at (b g u v k : ℕ) (hb : 2 ≤ b) :
    b^v ≤ b^u*(b^g)^k ∨ b^u*(b^g)^k ∣ b^v := by
  rw [← pow_mul, ← pow_add]
  rcases le_total v (u+g*k) with h|h
  · exact Or.inl (Nat.pow_le_pow_right (by omega) h)
  · exact Or.inr (pow_dvd_pow _ h)

/-- The producer can supply the conjunction. Its first projection
    still gives the original scale comparison. -/
theorem both (b g w s l u : ℕ) (hb : 2 ≤ b)
    (fits : b^s * b^l ∣ ((b^g)^42 * b^w)^2) :
    let V := scale (b^g) (b^w) (b^s) (b^l)
    (V ≤ b^u*(b^g)^10 ∨ b^u*(b^g)^10 ∣ V) ∧
    (V ≤ b^u*(b^g)^28 ∨ b^u*(b^g)^28 ∣ V) := by
  rw [scale_power b g w s l hb fits]
  exact ⟨compare_at _ _ _ _ _ hb, compare_at _ _ _ _ _ hb⟩

/-- Direct producer-to-separation interface, signed coefficients. -/
theorem band_separate (b g w s l u R U V W : ℕ) (Q C r j : ℤ)
    (hb : 2 ≤ b) (hg : 1 ≤ g)
    (rpow : R = b^g) (upow : U = b^u) (wpow : W = b^w)
    (vdef : V = scale R W (b^s) (b^l))
    (fits : b^s * b^l ∣ (R^42*W)^2)
    (hq : 0 < Q) (eqn : (R:ℤ)^42*W = U*Q) (hd : (R:ℤ)^730 ∣ Q)
    (hC : 0 < C) (hc : C < (R:ℤ)^700) (hr : |r| ≤ R) (hj : |j| ≤ R)
    (hn : r*U+j*V ≠ 0) (guard : V ≤ U*R^10 ∨ r ≠ 0) :
    ¬ (R:ℤ)^42*W ∣ C*(r*U+j*V) := by
  have hR : 2 ≤ (R:ℤ) := by
    have h : 2 ≤ R := hb.trans (rpow.symm ▸ (Nat.le_self_pow (by omega : g ≠ 0) b))
    exact_mod_cast h
  have hu : 0 < U := by rw [upow]; positivity
  have h28 : V ≤ U*R^28 ∨ U*R^28 ∣ V := by
    rw [vdef, rpow, wpow, upow]
    rw [rpow, wpow] at fits
    exact (both b g w s l u hb fits).2
  apply separate hR (by exact_mod_cast hu) (by positivity) hq eqn hd hC hc hr hj hn
  · exact guard.imp_left (fun h => by exact_mod_cast h)
  · rcases h28 with h|h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)

end Lumen.Band
