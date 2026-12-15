import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Lumen.Class24

def Q (Y a C k : ℤ) := Y*k*(k-1)+a*k+C
def drift (P Y C k ε ρ σ : ℤ) :=
  24*ε*k*P + Y - 8*P^2*(ρ+1) + 4*σ*P - 32*P^2*C

/-- Cube label after scaling F by 8P². -/
def cube (P Y k : ℤ) :=
  (8*P+1) * ((32*Y*k*(k-1)*P^2 + 8*Y*k*P + Y) % (64*P^3)) / (64*P^3)

/-- Arc hit including the edge coordinates. The scaled representative is
    forced into [0,64P³) by the fact that the candidate label is legal. -/
theorem hit (P Y a C k ε ρ σ z : ℤ) (hp : 0 < P)
    (hy : Y = 4*P*a + 3*ε)
    (hr : 0 ≤ ρ) (hr' : ρ < 4) (hs : 1 ≤ σ) (hs' : σ < 2*P)
    (hz : 0 ≤ z) (hz' : z < 2*P) (hq : Q Y a C k % (2*P) = z)
    (hd : -8*P^2 < drift P Y C k ε ρ σ)
    (hd' : drift P Y C k ε ρ σ < 8*P^2)
    (l : 16*P ≤ 4*(z+(if z ≥ σ then 0 else 2*P)-σ)*P + drift P Y C k ε ρ σ)
    (u : 4*(z+(if z ≥ σ then 0 else 2*P)-σ)*P + drift P Y C k ε ρ σ ≤ 8*P^2-16*P) :
    cube P Y k = 4*z+ρ+(if z ≥ σ then 1 else 0) := by
  let B := 8*P^2*(ρ+1) - 4*σ*P + drift P Y C k ε ρ σ
  let G := 32*P^2*z+B
  let L := 4*z+ρ+(if z ≥ σ then 1 else 0)
  have pp : 0 < P^2 := by positivity
  have b₁ : -8*P^2 < B := by
    dsimp [B]
    nlinarith only [hd, mul_nonneg hr pp.le, mul_lt_mul_of_pos_right hs' hp]
  have b₂ : B < 40*P^2 := by
    dsimp [B]
    nlinarith only [hd', mul_le_mul_of_nonneg_right (show ρ ≤ 3 by omega) pp.le,
      mul_pos (show 0 < σ by omega) hp]
  have l₁ := mul_le_mul_of_nonneg_left l hp.le
  have u₁ := mul_le_mul_of_nonneg_left u hp.le
  have eq : L*(64*P^3) ≤ (8*P+1)*G ∧ (8*P+1)*G < L*(64*P^3)+64*P^3 := by
    dsimp [G, B, L] at b₁ b₂ ⊢
    split_ifs at l₁ u₁ ⊢ <;> constructor <;> nlinarith only [pp, b₁, b₂, l₁, u₁]
  have leg : 0 ≤ L ∧ L ≤ 8*P := by dsimp [L]; split <;> omega
  have pos : 0 < 64*P^3 := by positivity
  have pos' : 0 < 8*P+1 := by positivity
  have low : 0 ≤ G := by
    by_contra! bad
    exact (not_lt_of_ge ((mul_nonneg leg.1 pos.le).trans eq.1)) (mul_neg_of_pos_of_neg pos' bad)
  have high : G < 64*P^3 := by
    by_contra! bad
    nlinarith only [eq.2, mul_le_mul_of_nonneg_left bad pos'.le,
      mul_le_mul_of_nonneg_right leg.2 pos.le]
  have hq' : z + 2*P*(Q Y a C k / (2*P)) = Q Y a C k := by
    rw [← hq]
    exact Int.emod_add_mul_ediv _ _
  have he : 32*Y*k*(k-1)*P^2 + 8*Y*k*P + Y = G + 64*P^3*(Q Y a C k / (2*P)) := by
    dsimp [G, B, drift, Q] at hq' ⊢
    linear_combination 8*k*P*hy - 32*P^2*hq'
  unfold cube
  rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt low high]
  exact (Int.ediv_eq_iff_of_pos pos).mpr eq

#print axioms hit
end Lumen.Class24
