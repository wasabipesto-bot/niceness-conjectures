import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Contributor: Lumen, model GPT-6
   Issue 193. Rank two and the final estimates. -/
namespace Lumen.Shifts

/-- Points (x,y), (u,v) in a half square, with slope coordinates
    s = y/(x+|y|), t = v/(u+|v|). -/
theorem angle {x y u v s t : ℝ} (hx : 0 < x) (hu : 0 < u)
    (h1 : x + |y| ≤ 2) (h2 : u + |v| ≤ 2)
    (hs : (x+|y|)*s = y) (ht : (u+|v|)*t = v)
    (hd : 0 < x*v-u*y) : x*v-u*y ≤ 4*(t-s) := by
  have h : x*v-u*y ≤ (x+|y|)*(u+|v|)*(t-s) := by
    have aux : 0 ≤ |y| * v - |v| * y := by
      rcases le_total y 0 with hy|hy
      · rw [abs_of_nonpos hy]
        linarith only [mul_nonneg (neg_nonneg.mpr hy) (sub_nonneg.mpr (neg_le_abs v))]
      · have hv : 0 < v := by
          by_contra! hh
          linarith only [hd, mul_nonpos_of_nonneg_of_nonpos hx.le hh, mul_nonneg hu.le hy]
        rw [abs_of_nonneg hv.le, abs_of_nonneg hy, mul_comm]
        simp
    linarith only [aux, congrArg (fun a => (x+|y|)*a) ht,
      congrArg (fun a => (u+|v|)*a) hs]
  have hst := pos_of_mul_pos_right (hd.trans_le h) (by positivity)
  linarith only [h, mul_le_mul_of_nonneg_right
    (mul_le_mul h1 h2 (by positivity) (by norm_num)) hst.le]

/-- Summation over J+1 rays. M gives the number of points on each ray. -/
theorem rays (M P : ℕ → ℝ) (q n : ℝ) (hq : 0 < q) (hn : 0 < n)
    (J : ℕ) (hj : 1 ≤ J) (left : -1 ≤ P 0) (right : P J ≤ 1)
    (hm : ∀ i ≤ J, 1 ≤ M i)
    (step : ∀ i < J, n*M i*M (i+1) ≤ 12*q*(P (i+1)-P i)) :
    n * (∑ i ∈ Finset.range (J+1), M i) ≤ 48*q := by
  have aux (k : ℕ) (hk : k ≤ J) :
      n * (∑ i ∈ Finset.range k, M i) ≤ 12*q*(P k-P 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h0 := hm k (by omega)
      have h1 := hm (k+1) hk
      linarith only [ih (by omega), step k hk, mul_le_mul_of_nonneg_left h1
        (mul_nonneg hn.le (by linarith only [h0] : 0 ≤ M k))]
  have last : n*M J ≤ 12*q*(P J-P (J-1)) := by
    have hh := step (J-1) (by omega)
    rw [Nat.sub_add_cancel hj] at hh
    have h0 := hm J le_rfl
    linarith only [hh, mul_le_mul_of_nonneg_left (hm (J-1) (by omega))
      (mul_nonneg hn.le (by linarith only [h0] : 0 ≤ M J))]
  have base : 0 ≤ P (J-1)-P 0 := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (J-1), M i := by
      apply Finset.sum_nonneg
      intro i hi
      have := Finset.mem_range.mp hi
      exact zero_le_one.trans (hm i (by omega))
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hn.le hsum).trans
      (aux (J-1) (by omega))) (by positivity)
  rw [Finset.sum_range_succ]
  linarith only [aux J le_rfl, last, mul_nonneg hq.le base,
    mul_le_mul_of_nonneg_left right hq.le, mul_le_mul_of_nonneg_left left hq.le]

#print axioms angle
#print axioms rays
/-- Two short normalized vectors. Taking determinants eliminates the
    large terms common to the column. -/
theorem align {T g h k U V : ℤ} (ht : 0 < T) (hg : 0 < g)
    (ha : T ∣ h*V-k*U)
    (h1 : 4*h^2 < T*g^2) (h2 : 4*k^2 < T*g^2)
    (h3 : 4*g^2*U^2 < T) (h4 : 4*g^2*V^2 < T) :
    h*V = k*U := by
  have h5 : 4*|h*V| < T := by
    have hu := mul_lt_mul_of_pos_left h4 (show 0 < T*g^2 by positivity)
    by_contra! bad
    have hq := pow_le_pow_left₀ ht.le bad 2
    rw [mul_pow, sq_abs] at hq
    linarith only [hu, mul_le_mul_of_nonneg_right h1.le
      (show 0 ≤ 4*g^2*V^2 by positivity), mul_le_mul_of_nonneg_left hq (sq_nonneg g)]
  have h6 : 4*|k*U| < T := by
    have hu := mul_lt_mul_of_pos_left h3 (show 0 < T*g^2 by positivity)
    by_contra! bad
    have hq := pow_le_pow_left₀ ht.le bad 2
    rw [mul_pow, sq_abs] at hq
    linarith only [hu, mul_le_mul_of_nonneg_right h2.le
      (show 0 ≤ 4*g^2*U^2 by positivity), mul_le_mul_of_nonneg_left hq (sq_nonneg g)]
  by_contra! bad
  have hd := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr bad)) (show T ∣ |h*V-k*U| by
    rw [← Int.natCast_natAbs, Int.dvd_natAbs]; exact ha)
  linarith only [h5, h6, hd, abs_sub (h*V) (k*U), ht]

/-- Upper bounds before summing the common line, with B = b^(1/3).
    m0 counts first representatives, m1 the rank-two classes,
    m2 the sparse lines and m3 the other lines. -/
theorem total {b B g T m n l m0 m1 m2 m3 : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hg : 1 ≤ g) (ht : 0 < T)
    (hn : 0 < n) (hu : n ≤ 10*B) (hnl : n ≤ 2*l)
    (hm : m = m0+m1+m2+m3) (h0 : m0 ≤ b)
    (h1 : m1*n ≤ 48*6*b*(4*B)) (h2 : m2 ≤ 48*b)
    (h3 : m3*l ≤ 2*T*(1800*B)) (h4 : b = g*T) (h5 : 0 ≤ m3) :
    m*n ≤ 10000*b*B := by
  have ht' : T ≤ b := by linarith only [h4, mul_le_mul_of_nonneg_right hg ht.le]
  rw [hm]
  linarith only [mul_le_mul_of_nonneg_right h0 hn.le, h1,
    mul_le_mul_of_nonneg_right h2 hn.le, mul_le_mul_of_nonneg_left hu hb.le,
    mul_le_mul_of_nonneg_left hnl h5, h3, mul_le_mul_of_nonneg_right ht' hB.le,
    mul_pos hb hB]

#print axioms align
#print axioms total
end Lumen.Shifts
