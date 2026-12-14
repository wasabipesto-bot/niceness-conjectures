import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
Cancellation uniform in the starting point and the linear coefficient.
A unit quadratic phase f satisfies f(n+1) = f(n) * w * z^n.
Only the second difference z has to be a root of unity.
-/

namespace Lumen.Cancellation
open Finset
open scoped ComplexConjugate

variable {f : ℕ → ℂ} {z w : ℂ} {D H N : ℕ}

private theorem unit_conj {x : ℂ} (hx : ‖x‖ = 1) : x * conj x = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
  simp

private theorem ortho
    (hf : ∀ n, ‖f n‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (step : ∀ n, f (n+1) = f n * w * z^n) (per : z^D = 1)
    (i j : ℕ) (distinct : i ≠ j → z^i ≠ z^j) :
    ∑ n ∈ range D, f (n+i) * conj (f (n+j)) =
      if i = j then (D : ℂ) else 0 := by
  split_ifs with hij
  · subst j
    simp [unit_conj (hf _)]
  let t := z^i * conj (z^j)
  have ht : t ≠ 1 := by
    intro he
    have hc := unit_conj (show ‖z^j‖ = 1 by simp [norm_pow, hz])
    exact distinct hij (mul_right_cancel₀
      (show conj (z^j) ≠ 0 from right_ne_zero_of_mul_eq_one hc) (he.trans hc.symm))
  have htD : t^D = 1 := by
    unfold t
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i D, Nat.mul_comm j D,
        pow_mul, pow_mul, per]
    simp
  let F (n : ℕ) := f (n+i) * conj (f (n+j))
  have inc : ∀ n, F (n+1) = t * F n := by
    intro n
    have hu := unit_conj (show ‖z^n‖ = 1 by simp [norm_pow, hz])
    unfold F t
    rw [show n+1+i = n+i+1 by omega, show n+1+j = n+j+1 by omega,
        step, step, pow_add, pow_add]
    simp only [map_mul]
    calc
      _ = z^i * conj (z^j) * (f (n+i) * conj (f (n+j))) *
          (w * conj w) * (z^n * conj (z^n)) := by ring
      _ = _ := by rw [hu, unit_conj hw, mul_one, mul_one]
  have powF : ∀ n, F n = t^n * F 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [inc, ih, pow_succ]; ring
  have hsum : (t-1) * ∑ n ∈ range D, F n = 0 := by
    rw [mul_sum]
    calc
      _ = ∑ n ∈ range D, (F (n+1) - F n) := by
        exact sum_congr rfl fun n _ => by rw [inc]; ring
      _ = 0 := by rw [sum_range_sub, powF D, htD, one_mul, sub_self]
  exact (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr ht)

private theorem energy
    (hf : ∀ n, ‖f n‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (step : ∀ n, f (n+1) = f n * w * z^n) (per : z^D = 1)
    (sep : ∀ i < H, ∀ j < H, i ≠ j → z^i ≠ z^j) :
    ∑ n ∈ range D, ‖∑ i ∈ range H, f (n+i)‖ ^ 2 = (H : ℝ) * D := by
  have h : ((∑ n ∈ range D, ‖∑ i ∈ range H, f (n+i)‖ ^ 2 : ℝ) : ℂ) =
      (H : ℂ) * D := by
    rw [Complex.ofReal_sum]
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      map_sum, sum_mul_sum]
    rw [sum_comm, sum_congr rfl (fun i _ => sum_comm)]
    calc
      _ = ∑ i ∈ range H, ∑ j ∈ range H, (if i = j then (D : ℂ) else 0) := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        exact ortho hf hw hz step per i j (sep i (mem_range.mp hi) j (mem_range.mp hj))
      _ = ∑ _i ∈ range H, (D : ℂ) :=
        sum_congr rfl fun i hi => by simp [sum_ite_eq, hi]
      _ = _ := by simp
  exact_mod_cast h

private theorem edge (hf : ∀ n, ‖f n‖ = 1) (N i : ℕ) :
    ‖(∑ n ∈ range N, f n) - ∑ n ∈ range N, f (n+i)‖ ≤ 2*(i : ℝ) := by
  have h := sum_range_add f N i
  rw [Nat.add_comm N i, sum_range_add] at h
  simp_rw [Nat.add_comm i] at h
  rw [show (∑ n ∈ range N, f n) - ∑ n ∈ range N, f (n+i) =
    (∑ n ∈ range i, f n) - ∑ n ∈ range i, f (N+n) by
      exact sub_eq_sub_iff_add_eq_add.mpr h.symm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans
  simp [hf, two_mul]

/-- An unweighted interval bound. D can be any period of z at least N,
including a multiple of the reduced denominator. -/
theorem interval
    (hf : ∀ n, ‖f n‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (step : ∀ n, f (n+1) = f n * w * z^n) (per : z^D = 1)
    (sep : ∀ i < H, ∀ j < H, i ≠ j → z^i ≠ z^j) (hND : N ≤ D) :
    (H : ℝ) * ‖∑ n ∈ range N, f n‖ ≤
      Real.sqrt ((N : ℝ) * (H * (D : ℝ))) + 2 * (H : ℝ)^2 := by
  let F (n : ℕ) := ∑ i ∈ range H, f (n+i)
  have e : ∑ n ∈ range N, ‖F n‖^2 ≤ (H : ℝ) * D := by
    rw [← energy hf hw hz step per sep]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hND) (by intros; positivity)
  have cs : (∑ n ∈ range N, ‖F n‖)^2 ≤ (N : ℝ) * ∑ n ∈ range N, ‖F n‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun n => ‖F n‖)
  have hF : ‖∑ n ∈ range N, F n‖ ≤ Real.sqrt ((N : ℝ)*(H*(D : ℝ))) := by
    apply (norm_sum_le _ _).trans
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr
      (cs.trans (mul_le_mul_of_nonneg_left e (by positivity)))
  rw [← Complex.norm_natCast, ← norm_mul, Complex.norm_natCast]
  apply (norm_le_insert' _ (∑ n ∈ range N, F n)).trans
  refine add_le_add hF ?_
  unfold F
  rw [sum_comm (s := range N) (t := range H)]
  rw [show (H : ℂ) * (∑ n ∈ range N, f n) =
    ∑ _i ∈ range H, ∑ n ∈ range N, f n by simp, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range H, 2*(H : ℝ) :=
      sum_le_sum fun i hi => (edge hf N i).trans (by
        have := (mem_range.mp hi).le
        gcongr)
    _ = _ := by simp; ring

#print axioms interval
end Lumen.Cancellation
