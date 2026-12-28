import RadixDraw

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R r m k l : ℕ} [NeZero p] [NeZero R]

/-- Conditional density of an ordered pair relative to two uniform proposals.
    The cube sees one more occupied position than the square. -/
def charge (x : Lower p R r) (w : Words p R m) (k : ℕ) : ℝ :=
  let d := path x w
  let n := 2*r + 2*k
  odds d n (digit w.1 k) * odds d (n+1) (digit w.2 k)

theorem pair_mass (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ) :
    mass (path x (turn w k a b)) (2*r+2*(k+1)) =
      mass (path x w) (2*r+2*k) * charge x (turn w k a b) k := by
  rw [show 2*r+2*(k+1) = 2*r+2*k+1+1 by omega, next_mass, next_mass,
    mass_eq (freeze x w hk.le a b), square, cube, mul_assoc]
  rfl

/-- The number of pairs still to expose is the recursive argument.
    The expectation over the p proposals per slot includes rejected proposals. -/
def draw (x : Lower p R r) (f : Words p R m → ℂ) : ℕ → ℕ → Words p R m → ℂ
  | 0, _, w => f w
  | l+1, k, w => 𝔼 a : Fin p, 𝔼 b : Fin p,
      let v := turn w k a.val b.val
      (charge x v k : ℂ) * draw x f l (k+1) v

theorem telescope (x : Lower p R r) (f : Words p R m → ℂ) (w : Words p R m)
    (h : k+l = m) :
    redraw p R m k (fun v => (paired p R ∅ x (high p R m v) : ℂ) * f v) w =
      (mass (path x w) (2*r+2*k) : ℂ) * draw x f l k w := by
  induction l generalizing k w with
  | zero =>
    have he : k = m := by omega
    rw [he, last, complete, draw]
  | succ l ih =>
    have hk : k < m := by omega
    rw [peel _ hk, draw, mul_expect]
    apply expect_congr rfl
    intro a _
    rw [mul_expect]
    apply expect_congr rfl
    intro b _
    rw [ih _ (by omega : k+1+l = m), pair_mass x w hk, Complex.ofReal_mul, mul_assoc]

/-- The distribution used for either letter. This form of the draw makes the
    square-first order explicit even before the product of the two factors. -/
theorem odds_eq {d e : Path p R} {n : ℕ} (h : ∀ j < n, d j = e j) (x : Letter p R) :
    odds d n x = odds e n x := by
  have he : fresh d n x ↔ fresh e n x := by
    unfold fresh
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [h i hi]
  simp only [odds, he, used_eq h]

theorem order (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ) :
    charge x (turn w k a b) k =
      odds (path x w) (2*r+2*k) (digit (shift w.1 k a) k) *
      odds (path x (turn w k a 0)) (2*r+2*k+1) (digit (shift w.2 k b) k) := by
  have hb : ∀ j < 2*r+2*k+1, path x (turn w k a b) j = path x (turn w k a 0) j := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | he
    · rw [freeze x w hk.le a b j hj', freeze x w hk.le a 0 j hj']
    · rw [he, square, square]; rfl
  dsimp only [charge]
  rw [odds_eq (freeze x w hk.le a b), odds_eq hb]
  rfl

end Lumen.Law
end
