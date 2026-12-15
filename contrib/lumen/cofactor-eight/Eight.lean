import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Lumen.Eight

/-- Lifting a residue from the prime field into one parity or the full interval. -/
theorem lift_mod (P l δ Z : ℤ) (hp : 0 < P) (hl : 0 < l)
    (hd : 0 ≤ δ) (hd' : δ < l) :
    (δ+l*Z) % (l*P) = δ+l*(Z%P) := by
  have h : δ+l*Z = δ+l*(Z%P) + (l*P)*(Z/P) := by
    linear_combination -l * Int.emod_add_mul_ediv Z P
  rw [h, Int.add_mul_emod_self_left]
  apply Int.emod_eq_of_lt
  · exact add_nonneg hd (mul_nonneg hl.le (Int.emod_nonneg Z hp.ne'))
  have v : Z%P + 1 ≤ P := by have := Int.emod_lt_of_pos Z hp; omega
  nlinarith only [hd', mul_le_mul_of_nonneg_left v hl.le]

/-- A prime-field hit lifts to exactly the same square and cube coordinate. -/
theorem lift_hit (P l δ Q c s p₀ C Z i : ℤ) (hp : 0 < P) (hl : 0 < l)
    (hd : 0 ≤ δ) (hd' : δ < l) (hQ : Q = δ+l*Z)
    (hc : c+p₀*s = δ+l*C)
    (hit : Z%P = (C+i*s)%P) :
    Q % (l*P) = (c+(p₀+l*i)*s) % (l*P) := by
  rw [hQ, show c+(p₀+l*i)*s = δ+l*(C+i*s) by linear_combination hc,
    lift_mod P l δ Z hp hl hd hd', lift_mod P l δ (C+i*s) hp hl hd hd', hit]

def binom (k : ℤ) : ℤ := k*(k-1)/2

/-- The numerator of F has denominator 8P². -/
def num (P Y k : ℤ) : ℤ := 64*Y*P^2*binom k + 8*Y*k*P + Y

theorem phase (P Y k q a v g l c n : ℤ) (hg : g*l = 8)
    (hy : q*Y = g*P*a+v) :
    num P Y (k+l*q*n) =
    8*P^2*g*(l*Y*binom (k+l*q*n)+l*a*n+c) +
    (8*Y*k*P+Y-8*g*c*P^2+8*l*v*n*P) := by
  unfold num
  linear_combination 8*l*n*P*hy - 8*P^2*Y*binom (k+l*q*n)*hg

/-- Rounding on the common arc, given the scaled remainder B = 8P² B'.
    lo and hi express the margins after replacing z by its lift. -/
theorem matched (P N g z Q B ρ : ℤ)
    (hp : 0 < P) (hg : 4 ≤ g) (hm : g*N = 8*P)
    (hz : 2 ≤ z) (hz' : z ≤ N-3) (hq : Q%N = z)
    (hb : -8*P^2 < B) (hb' : B < (g+1)*8*P^2)
    (σ : ℤ)
    (lo : 4*g*P ≤ B-(ρ+1)*8*P^2 + g*(z+(if z ≥ σ then 0 else N))*P)
    (hi : B-(ρ+1)*8*P^2 + g*(z+(if z ≥ σ then 0 else N))*P ≤ 8*P^2-4*g*P) :
    (8*P+1)*((8*P^2*g*Q+B)%(64*P^3))/(64*P^3) =
      g*z + ρ + (if z ≥ σ then 1 else 0) := by
  have he : z+N*(Q/N) = Q := by rw [← hq]; exact Int.emod_add_mul_ediv Q N
  have pp : 0 < P^2 := by positivity
  have gg : 4*P^2 ≤ g*P^2 := mul_le_mul_of_nonneg_right hg pp.le
  have gp : 0 ≤ g*P^2 := by linarith
  have z₁ : 0 ≤ 8*P^2*g*z+B := by
    nlinarith only [hb, pp, gg, mul_le_mul_of_nonneg_right hz gp]
  have zz : g*N*P^2 = 8*P^3 := by rw [hm]; ring
  have z₂ : 8*P^2*g*z+B < 64*P^3 := by
    nlinarith only [hb', pp, gg, zz, mul_le_mul_of_nonneg_right hz' gp]
  have eq : 8*P^2*g*Q+B = 8*P^2*g*z+B + (64*P^3)*(Q/N) := by
    linear_combination -8*P^2*g*he + 8*P^2*(Q/N)*hm
  rw [eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt z₁ z₂]
  apply (Int.ediv_eq_iff_of_pos (by positivity : 0 < 64*P^3)).mpr
  have a := mul_le_mul_of_nonneg_left lo hp.le
  have b := mul_le_mul_of_nonneg_left hi hp.le
  split_ifs at a b ⊢ <;> constructor <;> nlinarith only [pp, gg, hb, hb', zz, a, b]

#print axioms lift_hit
#print axioms phase
#print axioms matched
end Lumen.Eight
