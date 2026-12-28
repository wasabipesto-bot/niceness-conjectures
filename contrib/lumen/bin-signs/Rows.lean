import Split

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators

structure Decay (f : ℕ → ℝ) : Prop where
  zero : f 0 = 1
  lo : ∀ a, 0 ≤ f a
  hi : ∀ a, f a ≤ (2/5 : ℝ)^a

variable {f : ℕ → ℝ}

theorem Decay.small (h : Decay f) {a : ℕ} (ha : 0 < a) : |f a| ≤ 2/5 := by
  rw [abs_of_nonneg (h.lo a)]
  exact (h.hi a).trans (pow_le_of_le_one (by norm_num) (by norm_num) ha.ne')

theorem Decay.unit (h : Decay f) (a : ℕ) : |f a| ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [h.zero, abs_one]
  · exact (h.small ha).trans (by norm_num)

def cov (f : ℕ → ℝ) (a b : ℕ) := f (a+b) - f a * f b

theorem Decay.bound (h : Decay f) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    |f b| + |(5/3) * 2^a * cov f a b| ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [cov, h.zero]
  have hc : |cov f a b| ≤ (2/5 : ℝ)^(a+b) := by
    have hh := mul_le_mul (h.hi a) (h.hi b) (h.lo b) (by positivity)
    rw [← pow_add] at hh
    have hn := mul_nonneg (h.lo a) (h.lo b)
    unfold cov
    rw [abs_le]
    constructor <;> linarith [h.lo (a+b), h.hi (a+b)]
  have he : |(5/3) * 2^a * cov f a b| ≤ 8/15 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (5/3) * 2^a)]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (5/3) * 2^a)).trans ?_
    rw [pow_add, ← mul_assoc, mul_assoc (5/3:ℝ) (2^a), ← mul_pow]
    have hx : ((2:ℝ) * (2/5))^a ≤ 4/5 := by
      exact (pow_le_of_le_one (by norm_num) (by norm_num) ha.ne').trans (by norm_num)
    have hy : (2/5 : ℝ)^b ≤ 2/5 := pow_le_of_le_one (by norm_num) (by norm_num) hb.ne'
    exact (mul_le_mul (show (5/3)*((2:ℝ)*(2/5))^a ≤ 4/3 by linarith) hy
      (by positivity) (by norm_num)).trans (by norm_num)
  linarith [h.small hb]

/-- A single biased row, realized as the midpoint of two products. -/
theorem row (h : Decay f) {a : ℕ} (ha : 0 < a) :
    Sep (fun x y => f x * f y + if x = a then 2^a * cov f a y else 0) := by
  let u (x : ℕ) : ℝ := if x = a then 3/5 else 0
  let v (y : ℕ) := (5/3) * 2^a * cov f a y
  have hx (x : ℕ) : |f x| + |u x| ≤ 1 := by
    by_cases he : x = a
    · subst x
      simpa [u] using (show |f a| + |(3/5 : ℝ)| ≤ 1 by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 3/5)]
        linarith [h.small ha])
    · simpa [u, he] using h.unit x
  have hy (y : ℕ) : |f y| + |v y| ≤ 1 := h.bound ha y
  have plus := Sep.atom (fun x => f x + u x) (fun y => f y + v y)
    (fun x => (abs_add_le _ _).trans (hx x)) (fun y => (abs_add_le _ _).trans (hy y))
  have minus := Sep.atom (fun x => f x - u x) (fun y => f y - v y)
    (fun x => (abs_sub _ _).trans (hx x)) (fun y => (abs_sub _ _).trans (hy y))
  convert plus.half minus using 1
  funext x y
  by_cases he : x = a <;> simp only [u, v, he, ite_true, ite_false] <;> ring

/-- Geometric selection of a row. Only finitely many coins are needed
    when the lower count is bounded by n. -/
theorem rows (h : Decay f) (n t : ℕ) :
    Sep (fun x y => f x * f y +
      if t < x ∧ x ≤ t+n then 2^t * cov f x y else 0) := by
  induction n generalizing t with
  | zero =>
    convert Sep.atom f f h.unit h.unit using 1
    funext x y
    rw [ite_eq_right (by omega)]
    ring
  | succ n ih =>
    convert (row h (a := t+1) (by omega)).half (ih (t+1)) using 1
    funext x y
    by_cases he : x = t+1
    · subst x
      rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_right (by omega), pow_succ]
      ring
    · rw [ite_eq_right he, pow_succ]
      by_cases hx : t+1 < x ∧ x ≤ t+1+n
      · rw [ite_eq_left hx, ite_eq_left (by omega)]
        ring
      · rw [ite_eq_right hx, ite_eq_right (by omega)]
        ring

theorem joint {X Y : Type} (h : Decay f) (a : X → ℕ) (b : Y → ℕ)
    (n : ℕ) (hn : ∀ x, a x ≤ n) : Sep (fun x y => f (a x + b y)) := by
  convert (rows h n 0).pull a b using 1
  funext x y
  rcases Nat.eq_zero_or_pos (a x) with he | he
  · simp [he, h.zero]
  · rw [ite_eq_left ⟨he, by simpa using hn x⟩]
    unfold cov
    ring

end Lumen.Bins
end
