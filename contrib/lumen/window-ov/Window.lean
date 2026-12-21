import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6. Cube window, with the full carry left in. -/
namespace Lumen.OV

theorem full (B x y P F H R : ℕ)
    (h : 3*x = B+3*P+3*F) (hp : P*y^2 = H*B+R)
    (hx : B ∣ x^2) (hB : 0 < B)
    (low : 3*B*(R+F*y^2)+y^3 < B^2) (high : y^2+3*H < B) :
    (x*B+y)^3 / B^2 % B = y^2+3*H := by
  obtain ⟨l,hl⟩ := hx
  have he : (x*B+y)^3 =
      (3*B*(R+F*y^2)+y^3) + B^2*((y^2+3*H)+B*(x^3+3*l*y)) := by
    calc
      _ = x^3*B^3 + 3*x^2*B^2*y + 3*x*B*y^2 + y^3 := by ring
      _ = x^3*B^3 + 3*(B*l)*B^2*y + (B+3*P+3*F)*B*y^2 + y^3 := by rw [h,hl]
      _ = x^3*B^3 + 3*(B*l)*B^2*y + B^2*y^2 + 3*B*(P*y^2+F*y^2) + y^3 := by ring
      _ = _ := by rw [hp]; ring
  rw [he, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high]

theorem dot (b c dot tail window : ℕ)
    (hw : window = c^2+6*c*dot + b*tail)
    (hlo : c^2+6*c*dot < b) (hc : 0 < c) :
    window % b = c^2 + 6*c*dot ∧ (window % b ≤ c^2 ↔ dot = 0) := by
  rw [hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  constructor
  · rfl
  constructor
  · intro hh
    by_contra! hn
    have : 0 < 6*c*dot := by positivity
    omega
  · intro he
    simp [he]

theorem repeated (b n c : ℕ) (hb : 1 < b) (hc : c^2 < b)
    (hn : n % b^3 = c) :
    n^2/b % b = 0 ∧ n^2/b^2 % b = 0 := by
  have h : n^2 % b^3 = c^2 := by
    rw [Nat.pow_mod,hn]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hc (Nat.le_self_pow (by decide) b))
  have key (i : ℕ) (hi : i = 1 ∨ i = 2) : n^2/b^i % b = 0 := by
    have le : b ≤ b^i := Nat.le_self_pow (by omega) b
    have hd : b^i*b ∣ b^3 := by
      rw [← pow_succ]
      exact pow_dvd_pow b (by omega)
    have hl : n^2 % (b^i*b) = c^2 := by
      rw [← Nat.mod_mod_of_dvd _ hd,h]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hc (by nlinarith))
    rw [← Nat.mod_mul_right_div_self, hl]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hc le)
  simpa only [pow_one] using And.intro (key 1 (Or.inl rfl)) (key 2 (Or.inr rfl))

#print axioms full
#print axioms dot
#print axioms repeated
end Lumen.OV
