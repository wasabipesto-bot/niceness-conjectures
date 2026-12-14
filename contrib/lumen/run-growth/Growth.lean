import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Two local statements used in the argument for issue 15.
   All coefficient arrays below are already on the frequency side. -/

namespace Lumen.RunGrowth
open Finset

/-- A surviving bin must equal a prescribed short lift, once the
    modulus q dominates the indicated integer. No coprimality of R
    with the base is required. -/
theorem isolate {m h j q d R P l : ℤ} (hm : q ∣ m) (hd : 0 < d)
    (hbin : q ∣ d * (h + j)) (hlift : R * h = -P + l * (m+1))
    (hsize : (d * (-P + l + R*j)).natAbs < q.natAbs) :
    R * (h + j * (m+1)) = P * m := by
  have hv : q ∣ d * (-P + l + R*j) := by
    rw [show d * (-P + l + R*j) = d * (h+j) * R - m * (l*d) by
      linear_combination -d * hlift]
    exact dvd_sub (dvd_mul_of_dvd_left hbin _) (dvd_mul_of_dvd_left hm _)
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv hsize
  have e := (mul_eq_zero.mp h0).resolve_left hd.ne'
  linear_combination hlift + (m+1) * e

variable {I : Type*} [Fintype I] [AddCommGroup I]

/-- Estimate one coefficient of P²-(1-θ)P. Only the translates of
    the support of P seen at h need a local estimate on P+θ-C.
    The assumption hAC is the coefficient of the identity AC=A. -/
theorem projection [DecidableEq I] (A C P : I → ℂ) (θ : ℂ) (h : I)
    {ε δ : ℝ}
    (hAC : (∑ j, A j * C (h-j)) = A h)
    (hAP : ∀ j, ‖A j - P j‖ ≤ ε)
    (hlocal : ∀ j, P j ≠ 0 →
      ‖P (h-j) + (if j = h then θ else 0) - C (h-j)‖ ≤ δ) :
    ‖(∑ j, P j * P (h-j)) - (1-θ) * P h‖ ≤
      δ * (∑ j, ‖P j‖) + ε * (∑ j, ‖C j‖) + ε := by
  let X (j : I) := P j * (P (h-j) + (if j = h then θ else 0) - C (h-j))
  let Y (j : I) := (P j - A j) * C (h-j)
  have hid : (∑ j, P j * P (h-j)) - (1-θ) * P h =
      (∑ j, X j) + (∑ j, Y j) + (A h - P h) := by
    simp only [X, Y, mul_sub, mul_add, sub_mul, sum_sub_distrib, sum_add_distrib,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, hAC]
    ring
  have hx : ‖∑ j, X j‖ ≤ δ * (∑ j, ‖P j‖) := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    by_cases hj : P j = 0
    · simp [X, hj]
    · unfold X
      rw [norm_mul, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hlocal j hj) (norm_nonneg _)
  have hy : ‖∑ j, Y j‖ ≤ ε * (∑ j, ‖C j‖) := by
    rw [← Equiv.sum_comp (Equiv.subLeft h) (fun j => ‖C j‖), mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    unfold Y
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hAP j) (norm_nonneg _)
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hx hy)) (hAP h))

/-- Even with entries exactly at either endpoint, there is a gap
    for a list shorter than the number of scales. -/
theorem gap {J : Type*} [Fintype J] {n : ℕ} (H : ℕ → ℝ) (x : J → ℝ)
    (mono : Monotone H) (size : Fintype.card J ≤ n) :
    ∃ i ≤ n, ∀ j, x j ≤ H i ∨ H (i+1) ≤ x j := by
  by_contra! he
  have hf (i : Fin (n+1)) : ∃ j, H i.val < x j ∧ x j < H (i.val+1) :=
    he i.val (Nat.le_of_lt_succ i.isLt)
  choose f h using hf
  have asc (i j : Fin (n+1)) (lt : i < j) : x (f i) < x (f j) :=
    (h i).2.trans_le ((mono (show i.val+1 ≤ j.val from lt)).trans (h j).1.le)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le size)
  exact ne ((show StrictMono (fun i => x (f i)) from fun {_ _} => asc _ _).injective
    (congrArg x eq))

#print axioms gap
#print axioms isolate
#print axioms projection
end Lumen.RunGrowth
