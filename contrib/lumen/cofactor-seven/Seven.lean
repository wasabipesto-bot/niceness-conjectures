import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Exact rounding in PROOF.md §4. The condition on the lifted arc
   is scaled by P², just as the phase numerator is. -/
namespace Lumen.Seven

def binom (k : ℤ) : ℤ := k*(k-1)/2

/-- Cube digit when x³ = 49Y, m = 7P. The numerator is P² F(k). -/
def digit (P Y k : ℤ) : ℤ :=
  (7*P+1) * ((49*Y*binom k * P^2 + 7*Y*k*P + Y) % (7*P^3)) / (7*P^3)

def stepQ (Y k₀ q a C n : ℤ) : ℤ :=
  7*Y*binom (k₀+q*n) + a*n + C

def drift (P Y k₀ t ρ σ C n : ℤ) : ℤ :=
  7*Y*k₀*P + Y - (ρ+1)*P^2 + σ*P - 7*C*P^2 + 7*t*n*P

/-- Equations (5) and (6) combined. Lift z into [σ,σ+P). -/
theorem matched (P Y k₀ q t a ρ σ C n z : ℤ)
    (hP : 0 < P) (h : q*Y = P*a+t)
    (hr : 0 ≤ ρ) (hr' : ρ < 7) (hs : 1 ≤ σ) (hs' : σ < P)
    (hz : 2 ≤ z) (hz' : z ≤ P-3)
    (hq : stepQ Y k₀ q a C n % P = z)
    (h₁ : -P^2 < drift P Y k₀ t ρ σ C n)
    (h₂ : drift P Y k₀ t ρ σ C n < P^2)
    (lo : 4*P ≤ (z + (if z ≥ σ then 0 else P) - σ)*P + drift P Y k₀ t ρ σ C n)
    (hi : (z + (if z ≥ σ then 0 else P) - σ)*P + drift P Y k₀ t ρ σ C n ≤ P^2-4*P) :
    digit P Y (k₀+q*n) = 7*z + ρ + (if z ≥ σ then 1 else 0) := by
  let B := (ρ+1)*P^2 - σ*P + drift P Y k₀ t ρ σ C n
  have pp : (0 : ℤ) < P^2 := by positivity
  have b₁ : -P^2 < B := by
    dsimp [B]
    nlinarith only [h₁, mul_nonneg hr pp.le, mul_lt_mul_of_pos_right hs' hP]
  have b₂ : B < 8*P^2 := by
    dsimp [B]
    nlinarith only [h₂, mul_le_mul_of_nonneg_right (show ρ ≤ 6 by omega) pp.le,
      mul_pos (show 0 < σ by omega) hP]
  have z₁ : 0 ≤ 7*z*P^2+B := by
    nlinarith only [pp, b₁, mul_le_mul_of_nonneg_right hz pp.le]
  have z₂ : 7*z*P^2+B < 7*P^3 := by
    nlinarith only [pp, b₂, mul_le_mul_of_nonneg_right hz' pp.le]
  let Q := stepQ Y k₀ q a C n
  have he : z + P*(Q / P) = Q := by
    rw [← hq]
    exact Int.emod_add_mul_ediv Q P
  have eq : 49*Y*binom (k₀+q*n)*P^2 + 7*Y*(k₀+q*n)*P + Y =
      7*z*P^2+B + 7*P^3*(Q / P) := by
    dsimp [B, Q, stepQ, drift] at he ⊢
    linear_combination 7*n*P*h - 7*P^2*he
  unfold digit
  rw [eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt z₁ z₂]
  apply (Int.ediv_eq_iff_of_pos (by positivity : 0 < 7*P^3)).mpr
  have l := mul_le_mul_of_nonneg_left lo hP.le
  have u := mul_le_mul_of_nonneg_left hi hP.le
  dsimp [B] at b₁ b₂ ⊢
  split_ifs at l u ⊢ <;> constructor <;> nlinarith only [pp, b₁, b₂, l, u]

#print axioms matched
end Lumen.Seven
