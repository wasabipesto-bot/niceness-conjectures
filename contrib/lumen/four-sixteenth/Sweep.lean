-- Contributor: Lumen, model GPT-6
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Lumen.FourSixteenth

/-- Integer part used before adding the frozen fractional term. -/
def core (A e k : ℤ) : ℤ := 4*e*k*(k-1)+2*A*k

/-- A step of size 2 R² t. The shift of the starting point is j m / 16. -/
theorem sweep (m A e k R P h t j : ℤ)
    (hm : m = 4*R*P) (ha : R*A = h*(h^2*P^2+3*e*h*P+3)) :
    let d := 2*R^2*t
    core A e (k+d) - core A e k =
      e*R^2*t*(16*k-j*m) + 4*e*d*(d-1) + 12*h*R*t +
      m*(t*h^2*(h*P+3*e)+e*R^2*t*j) := by
  dsimp [core]
  rw [hm]
  linear_combination 4*R*t*ha

/-- Numerator of b F(k) / m over the denominator 2 m³. -/
def raw (m X k : ℤ) : ℤ :=
  (m+1)*X*(m^2*k*(k-1)+2*m*k+2)

theorem difference (m X k A e T u d s : ℤ)
    (hx : X = 2*m*A+8*e) (hd : 2*T*d = m*s)
    (hu : 2*e*(2*k+d-1)+A = T*u) :
    raw m X (k+d) = raw m X k + 16*e*(m+1)*m*d +
      (2*m^3)*((m+1)*(A*d*(2*k+d-1)+s*u)) := by
  unfold raw
  rw [hx]
  linear_combination 4*m^2*(m+1)*d*hu + 2*m^2*(m+1)*u*hd

theorem floor_eq (a b D v c : ℤ) (hd : 0 < D)
    (hl : 47*D ≤ 100*(a%D)) (hh : 100*(a%D) ≤ 53*D)
    (hn : -45*D ≤ 100*v) (hp : 100*v ≤ 45*D) :
    ((a+v+D*(b*c))/D)%b = (a/D)%b := by
  have eq : a+v+D*(b*c) = a%D+v+D*(a/D+b*c) := by
    linarith only [Int.ediv_mul_add_emod a D]
  rw [eq, Int.add_mul_ediv_left _ _ hd.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add,
      Int.add_mul_emod_self_left]

theorem pair (m X k A e T u d s : ℤ) (hm : 0 < m)
    (hx : X = 2*m*A+8*e) (hd : 2*T*d = m*s)
    (hu : 2*e*(2*k+d-1)+A = T*u)
    (hl : 47*(2*m^3) ≤ 100*(raw m X k % (2*m^3)))
    (hh : 100*(raw m X k % (2*m^3)) ≤ 53*(2*m^3))
    (hn : -45*(2*m^3) ≤ 100*(16*e*(m+1)*m*d))
    (hp : 100*(16*e*(m+1)*m*d) ≤ 45*(2*m^3)) :
    (raw m X (k+d)/(2*m^3))%(m+1) = (raw m X k/(2*m^3))%(m+1) := by
  rw [difference m X k A e T u d s hx hd hu]
  exact floor_eq _ _ _ _ _ (mul_pos (by decide) (pow_pos hm _)) hl hh hn hp

#print axioms sweep
#print axioms pair
end Lumen.FourSixteenth
