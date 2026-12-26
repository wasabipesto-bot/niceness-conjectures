import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Integer ingredients of the argument in issue 175. -/
namespace Lumen.Slopes

/-- In one digit the square difference is linear even after wrap. -/
theorem wrapped (x w c b v : ℤ) :
    c*((x+w-b*v)^2-x^2) =
      2*c*w*x + c*w^2 + b*(c*v*(b*v-2*x-2*w)) := by ring

/-- The numerator after suppressing one-variable terms and clearing D². -/
def block (D x y u v : ℤ) := (u + D*v)*(D*x+y)

theorem mixed (D x x' y y' u u' v v' : ℤ) :
    block D x y u v - block D x' y u' v - block D x y' u v' +
      block D x' y' u' v' =
    D^2 * ((x-x')*(v-v')) + (u-u')*(y-y') := by
  unfold block
  ring

/-- Values ordered within each pair. Less than one unit of error
after clearing D² forces the mixed product to vanish. -/
theorem corner {D u v y z l : ℤ}
    (hu : 0 ≤ u - v) (hu' : u-v < D)
    (hy : 0 ≤ y - z) (hy' : y-z < D)
    (h1 : -1 < (u-v)*(y-z)-D^2*l) (h2 : (u-v)*(y-z)-D^2*l < 1) :
    u = v ∨ y = z := by
  have hd : 0 < D := by omega
  have hlt : (u-v)*(y-z) < D^2 := by
    rw [sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu'.le hy)
      (mul_lt_mul_of_pos_left hy' hd)
  have h0 : (u-v)*(y-z) = D^2*l := by omega
  have hz : l ≤ 0 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ l by omega) (sq_nonneg D)
    rw [mul_one] at h
    omega
  have hz' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) hz
  have hp : (u-v)*(y-z) = 0 := le_antisymm (h0 ▸ hz' : (u-v)*(y-z) ≤ 0)
    (mul_nonneg hu hy)
  rcases mul_eq_zero.mp hp with h | h <;> omega

/-- At most two preimages per digit, including even b. -/
theorem twoPreimages {b c w x y z : ℕ} (hc : b.Coprime c)
    (hx : x < y) (hy : y < z) (hz : z < b)
    (h1 : w + 2*c*x ≡ w + 2*c*y [MOD b])
    (h2 : w + 2*c*y ≡ w + 2*c*z [MOD b]) : False := by
  have sep : ∀ i j : ℕ, i < j → w + 2*c*i ≡ w + 2*c*j [MOD b] → b ≤ 2*(j-i) := by
    intro i j hij h
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hij.le
    rw [hr, mul_add, ← add_assoc] at h
    have hdiv := (Nat.modEq_iff_dvd' (by omega)).mp h
    rw [Nat.add_sub_cancel_left, show 2*c*r = 2*r*c by ring] at hdiv
    have := Nat.le_of_dvd (show 0 < 2*r by omega) (hc.dvd_of_dvd_mul_right hdiv)
    omega
  have := sep x y hx h1
  have := sep y z hy h2
  omega

set_option maxHeartbeats 1000000 in
/-- The fourth Boolean difference of the square of a quadratic.
a,b,c,d are singletons. The six edges are in lexicographic order. -/
theorem complementary (z a b c d ab ac ad bc bd cd : ℤ) :
    z^2
    - (z+a)^2 - (z+b)^2 - (z+c)^2 - (z+d)^2
    + (z+a+b+ab)^2 + (z+a+c+ac)^2 + (z+a+d+ad)^2
    + (z+b+c+bc)^2 + (z+b+d+bd)^2 + (z+c+d+cd)^2
    - (z+a+b+c+ab+ac+bc)^2 - (z+a+b+d+ab+ad+bd)^2
    - (z+a+c+d+ac+ad+cd)^2 - (z+b+c+d+bc+bd+cd)^2
    + (z+a+b+c+d+ab+ac+ad+bc+bd+cd)^2 =
    2*(ab*cd+ac*bd+ad*bc) := by ring

theorem expansion (n d a b c r : ℤ) :
    (n+d*(a+b+c+r))^3 =
    n^3 + 3*d*n^2*(a+b+c+r) + 3*d^2*n*(a^2+b^2+c^2+r^2)
      + 6*d^2*n*(a*b+a*c+a*r+b*c+b*r+c*r) + d^3*(a+b+c+r)^3 := by ring

/-- Odd admissible case b = 4*k+1. Use r = 2*k-1. -/
theorem oddSieve (k : ℤ) :
    (2*k-1)^2 + (2*k-1)^3 - (4*k+1)*(2*k) = (4*k)*(2*k^2-4*k) := by ring

#print axioms oddSieve
#print axioms wrapped
#print axioms mixed
#print axioms corner
#print axioms twoPreimages
#print axioms complementary
#print axioms expansion
end Lumen.Slopes
