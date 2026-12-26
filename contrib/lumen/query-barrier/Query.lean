import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Exact e = 1 extraction for the unrestricted WQ of C4.3. -/
namespace Lumen.Query

/-- The contribution below the cut is kept until the floor.
The high bound puts the resulting quotient in the s-digit window. -/
theorem window (b B x y P F H R : ℕ)
    (h : x = B + P + F) (hp : P*y^2 = H*B + R)
    (hx : b*B ∣ x^2) (hb : 0 < b) (hB : 0 < B)
    (low : 3*B*(R+F*y^2)+y^3 < B^2) (high : 3*(y^2+H)/b < B) :
    (x*B+y)^3 / (b*B^2) % B = 3*(y^2+H)/b := by
  obtain ⟨l,hl⟩ := hx
  have he : (x*B+y)^3 =
      (3*B*(R+F*y^2)+y^3) + B^2*(3*(y^2+H)+b*(B*(l*(x*B+3*y)))) := by
    calc
      _ = x^2*B^2*(x*B+3*y) + 3*x*B*y^2 + y^3 := by ring
      _ = (b*B*l)*B^2*(x*B+3*y) + 3*(B+P+F)*B*y^2 + y^3 := by
        rw [hl, h]
      _ = (b*B*l)*B^2*(x*B+3*y) + 3*B*(B*y^2+P*y^2+F*y^2) + y^3 := by ring
      _ = _ := by rw [hp]; ring
  rw [he, Nat.mul_comm b (B^2), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low,
    zero_add, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt high]

/-- The entire dot product contributes just one carry bit. -/
theorem carry (b c dot tail : ℕ)
    (hb : b = 3*c^2+9) (hc : 2 ≤ c) (hd : 10*dot < c) :
    (3*c^2 + 6*c*dot + b^2*tail)/b =
      (if dot = 0 then 0 else 1) + b*tail := by
  have hp : 0 < b := by omega
  rw [show b^2*tail = b*(b*tail) by ring, Nat.add_mul_div_left _ _ hp]
  split
  · next hz => rw [hz, mul_zero, add_zero, Nat.div_eq_of_lt (by omega : 3*c^2 < b)]
  · next hz =>
      have hlo : b ≤ 3*c^2 + 6*c*dot := by nlinarith [show 1 ≤ dot by omega]
      have hhi : 3*c^2 + 6*c*dot < 2*b := by nlinarith
      rw [Nat.div_eq_of_lt_le (k := 1) (by nlinarith) (by nlinarith)]

/-- For the fixed suffix y=b one has x ≡ 1 mod b, so the highest
position gets B/b. The term 3x² provides the selectable digits. -/
theorem fixed (b B E T : ℕ) (hb : 1 < b) (hB : 0 < B)
    (ht : B = b*T) (hx : B ∣ E^2) (hd : b ∣ E)
    (low : 3*b*(1+E)*B + b^2 < B^2)
    (high : T+3+6*E+3*b < B) :
    ((1+B+E)*B+b)^3 / (b*B^2) % B = T+3+6*E+3*b := by
  obtain ⟨l,hl⟩ := hx
  have hc : ∃ k, (1+B+E)^3 = 1+b*k := by
    obtain ⟨j,hj⟩ := hd
    exact ⟨(T+j)*(3+3*(B+E)+(B+E)^2), by rw [ht,hj]; ring⟩
  obtain ⟨k,hk⟩ := hc
  have hs : (1+B+E)^2 = 1+2*E+B*(2+B+2*E+l) := by
    rw [show (1+B+E)^2 = 1+2*E+E^2+B*(2+B+2*E) by ring, hl]
    ring
  have he : ((1+B+E)*B+b)^3 = b*((3*b*(1+E)*B+b^2) +
      B^2*((T+3+6*E+3*b)+B*(k+3*(2+B+2*E+l)))) := by
    calc
      _ = (1+B+E)^3*B^3+3*(1+B+E)^2*B^2*b+3*(1+B+E)*B*b^2+b^3 := by ring
      _ = _ := by rw [hk,hs,ht]; ring
  rw [he, Nat.mul_div_mul_left _ _ (by omega : 0 < b),
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high]

#print axioms window
#print axioms carry
#print axioms fixed
end Lumen.Query
