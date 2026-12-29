import FreeLetter

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Continue
open Finset Lumen.Law Lumen.Bins Lumen.Adjacent
open Lumen.Energy (Words)
open scoped BigOperators Classical

variable {p R m k r l n : ℕ} [NeZero p] [NeZero R]

def density (x : Lower p R r) (v : Words p R m) (k : ℕ) : ℝ :=
  let d := path x v
  let j := 2*r+2*k
  rate d j (d j) * rate d (j+1) (d (j+1))

theorem density_nonneg (x : Lower p R r) (v : Words p R m) (k : ℕ) :
    0 ≤ density x v k := mul_nonneg (rate_nonneg ..) (rate_nonneg ..)

theorem pair_room (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ)
    (hd : room (path x w) (2*r+2*k) (2*(l+1))) (he : density x (turn w k a b) k ≠ 0) :
    room (path x (turn w k a b)) (2*r+2*(k+1)) (2*l) := by
  rw [show 2*(l+1) = 2*l+1+1 by omega] at hd
  rw [show 2*r+2*(k+1) = 2*r+2*k+1+1 by omega]
  have h := (room_eq (h := 2*l+1+1) (show agree _ _ _ from freeze x w hk.le a b)).mpr hd
  exact room_next (room_next h (left_ne_zero_of_mul he)) (right_ne_zero_of_mul he)

/-- The cube distribution uses the alphabet after the square. -/
theorem ordered (x : Lower p R r) (w : Words p R m) (hk : k < m) (a b : ℕ) :
    density x (turn w k a b) k =
      rate (path x w) (2*r+2*k) (digit (shift w.1 k a) k) *
      rate (path x (turn w k a 0)) (2*r+2*k+1) (digit (shift w.2 k b) k) := by
  have hb : agree (path x (turn w k a b)) (path x (turn w k a 0)) (2*r+2*k+1) := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | he
    · rw [freeze x w hk.le a b j hj', freeze x w hk.le a 0 j hj']
    · rw [he, square, square]; rfl
  dsimp only [density]
  rw [rate_eq (show agree _ _ _ from freeze x w hk.le a b), rate_eq hb, square, cube]
  rfl

theorem first_room (x : Lower p R r) (w : Words p R m) (hk : k < m) (a : ℕ)
    (hd : room (path x w) (2*r+2*k) (2*(l+1)))
    (ha : rate (path x w) (2*r+2*k) (digit (shift w.1 k a) k) ≠ 0) :
    room (path x (turn w k a 0)) (2*r+2*k+1) (2*l+1) := by
  rw [show 2*(l+1) = 2*l+1+1 by omega] at hd
  have h : agree (path x (turn w k a 0)) (path x w) (2*r+2*k) := freeze x w hk.le a 0
  apply room_next ((room_eq h).mpr hd)
  rw [rate_eq h,square]
  exact ha

theorem pair_average (hc : p.Coprime R) (x : Lower p R r) (w : Words p R m) (hk : k < m)
    (hd : room (path x w) (2*r+2*k) (2*(l+1))) :
    (𝔼 a : Fin p, 𝔼 b : Fin p, density x (turn w k a.val b.val) k) = 1 := by
  have h := hd
  rw [show 2*(l+1) = 2*l+1+1 by omega] at h
  refine Eq.trans ?_ (rate_average hc h w.1 hk)
  apply expect_congr rfl
  intro a _
  simp_rw [ordered x w hk]
  rw [← mul_expect]
  by_cases ha : rate (path x w) (2*r+2*k) (digit (shift w.1 k a.val) k) = 0
  · rw [ha,zero_mul]
  · rw [rate_average hc (first_room x w hk a.val hd ha) w.2 hk, mul_one]

end Lumen.Continue
end
