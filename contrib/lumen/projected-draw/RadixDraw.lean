import Remaining

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Law
open Finset Lumen.Energy Lumen.Bins
open scoped BigOperators Classical

variable {p R k m r : ℕ} [NeZero p] [NeZero R]

def turn (w : Words p R m) (k a b : ℕ) : Words p R m :=
  (shift w.1 k a, shift w.2 k b)

omit [NeZero p] [NeZero R] in
theorem shift_step (w : DigitWord p R m) (hk : k < m) (a b : ℕ) :
    shift w k (a+p*b) = shift (shift w k a) (k+1) b := by
  have he : (p*R)^(k+1)*R^(m-(k+1)) = (p*R)^k*R^(m-k)*p := by
    rw [show m-k = m-(k+1)+1 by omega, pow_succ, pow_succ]
    ring
  unfold shift offsetStep
  rw [he, mul_add, ← mul_assoc _ p b, Nat.cast_add, add_assoc]

omit [NeZero p] [NeZero R] in
theorem turn_step (w : Words p R m) (hk : k < m) (a b u v : ℕ) :
    turn w k (a+p*u) (b+p*v) = turn (turn w k a b) (k+1) u v :=
  Prod.ext (shift_step _ hk _ _) (shift_step _ hk _ _)

omit [NeZero R] in
theorem peel (w : Words p R m) (hk : k < m) (F : Words p R m → ℂ) :
    redraw p R m k F w =
      𝔼 a : Fin p, 𝔼 b : Fin p, redraw p R m (k+1) F (turn w k a.val b.val) := by
  have he : p * p^(m-(k+1)) = p^(m-k) := by
    rw [← pow_succ', show m-(k+1)+1 = m-k by omega]
  change (𝔼 a : Fin (p^(m-k)), 𝔼 b : Fin (p^(m-k)), F (turn w k a.val b.val)) = _
  rw [← radix he (NeZero.pos p) (fun i => 𝔼 b : Fin (p^(m-k)), F (turn w k i b.val))]
  apply expect_congr rfl
  intro a _
  conv_rhs =>
    unfold redraw
    rw [expect_comm]
  apply expect_congr rfl
  intro u _
  rw [← radix he (NeZero.pos p) (fun j => F (turn w k (a.val+p*u.val) j))]
  apply expect_congr rfl
  intro b _
  apply expect_congr rfl
  intro v _
  rw [turn_step _ hk]
  rfl

omit [NeZero R] in
theorem last (w : Words p R m) (F : Words p R m → ℂ) : redraw p R m m F w = F w := by
  simp [redraw, offsetStep]
  exact congrArg F (add_zero w)

theorem freeze (x : Lower p R r) (w : Words p R m) (hk : k ≤ m) (a b : ℕ) :
    ∀ j < 2*r+2*k, path x (turn w k a b) j = path x w j := by
  intro j hj
  unfold path
  split
  · rfl
  · have hn : (j-2*r)/2 < k := by omega
    split <;> exact old _ hk _ _ hn

theorem square (x : Lower p R r) (w : Words p R m) (k : ℕ) :
    path x w (2*r+2*k) = digit w.1 k := by
  simp [path]

theorem cube (x : Lower p R r) (w : Words p R m) (k : ℕ) :
    path x w (2*r+2*k+1) = digit w.2 k := by
  simp only [path, dite_eq_right (by omega : ¬ 2*r+2*k+1 < 2*r),
    show 2*r+2*k+1-2*r = 2*k+1 by omega,
    show (2*k+1)%2 = 1 by omega, show (2*k+1)/2 = k by omega]
  simp

end Lumen.Law
end
