import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi

/-! A moment comparison for a signed linear combination of events.
    Δ will be the difference of expectations under two laws on Ω. -/

namespace Lumen.Transfer
open Finset

variable {Ω ι : Type*} [Fintype ι]

/-- Arbitrary repetitions allowed. A constant event can be used for centering. -/
theorem moment (Δ : (Ω → ℝ) →ₗ[ℝ] ℝ) (F : ι → Ω → ℝ) (c : ι → ℝ)
    (p : ℕ) (ε : ℝ)
    (h : ∀ a : Fin p → ι, |Δ (fun x => ∏ j, F (a j) x)| ≤ ε) :
    |Δ (fun x => (∑ i, c i * F i x)^p)| ≤ (∑ i, |c i|)^p * ε := by
  classical
  have expansion : (fun x => (∑ i, c i * F i x)^p) =
      ∑ a : Fin p → ι, (∏ j, c (a j)) • (fun x => ∏ j, F (a j) x) := by
    funext x
    rw [Finset.sum_apply]
    have e := Fintype.prod_sum (κ := fun _ : Fin p => ι)
      (fun (_ : Fin p) (i : ι) => c i * F i x)
    simpa only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib,
      sum_apply, Pi.smul_apply, smul_eq_mul] using e
  have weight : (∑ i, |c i|)^p = ∑ a : Fin p → ι, ∏ j, |c (a j)| := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      Fintype.prod_sum (κ := fun _ : Fin p => ι) (fun (_ : Fin p) (i : ι) => |c i|)
  rw [expansion, map_sum, weight, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a _
  rw [map_smul, smul_eq_mul, abs_mul, abs_prod]
  exact mul_le_mul_of_nonneg_left (h a) (prod_nonneg fun _ _ => abs_nonneg _)

#print axioms moment

variable {W : Type*} [Fintype W] {b : ℕ}

open Classical in
noncomputable def avoid (A : W → Finset (Fin b)) (x : W → Fin b) : ℝ :=
  if ∀ w, x w ∉ A w then 1 else 0

open Classical in
noncomputable def missing (C : Set W) (x : W → Fin b) : ℝ :=
  ∑ a : Fin b, if ∀ w ∈ C, x w ≠ a then (1 : ℝ) else 0

private abbrev Term (b : ℕ) := Option (Fin b ⊕ Fin b)

open Classical in
private noncomputable def ban (C : Set W) (i : Term b) (w : W) : Finset (Fin b) :=
  match i with
  | none => ∅
  | some (.inl a) => if w ∈ C then {a} else ∅
  | some (.inr a) => {a}

private def coeff (d : ℝ) (i : Term b) : ℝ :=
  match i with
  | none => -d
  | some (.inl _) => 1
  | some (.inr _) => -1

private theorem combine (C : Set W) {p : ℕ} (a : Fin p → Term b) :
    (fun x => ∏ j, avoid (ban C (a j)) x) =
      avoid (fun w => univ.biUnion fun j => ban C (a j) w) := by
  classical
  funext x
  unfold avoid
  rw [prod_boole]
  simp only [mem_univ, forall_const, mem_biUnion, not_exists, not_and]
  simp only [show (∀ j, ∀ w, x w ∉ ban C (a j) w) ↔ (∀ w, ∀ j, x w ∉ ban C (a j) w)
    from forall_comm]

private theorem expand (C : Set W) (x : W → Fin b) (d : ℝ) :
    ∑ i : Term b, coeff d i * avoid (ban C i) x =
      missing C x - missing Set.univ x - d := by
  classical
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  have hc (a : Fin b) : avoid (ban C (some (.inl a))) x =
      if ∀ w ∈ C, x w ≠ a then (1 : ℝ) else 0 := by
    have he (w : W) : (x w ∉ ban C (some (.inl a)) w) ↔ (w ∈ C → x w ≠ a) := by
      by_cases hw : w ∈ C <;> simp [ban, hw]
    simp only [avoid, he]
  simp only [hc, coeff, one_mul, neg_one_mul, sum_neg_distrib]
  simp [avoid, ban, missing]
  ring

/-- Mixed avoidance for position-dependent sets of at most p labels implies
    transfer of the centered p-th moment of labels new outside C. -/
theorem newLabels (Δ : ((W → Fin b) → ℝ) →ₗ[ℝ] ℝ) (C : Set W)
    (p : ℕ) (ε d : ℝ) (hd : 0 ≤ d)
    (h : ∀ A : W → Finset (Fin b), (∀ w, (A w).card ≤ p) → |Δ (avoid A)| ≤ ε) :
    |Δ (fun x => (missing C x - missing Set.univ x - d)^p)| ≤ (d + b + b)^p * ε := by
  classical
  have hm (a : Fin p → Term b) : |Δ (fun x => ∏ j, avoid (ban C (a j)) x)| ≤ ε := by
    rw [combine]
    refine h _ fun w => ?_
    have h1 (i : Term b) : (ban C i w).card ≤ 1 := by
      rcases i with _ | (i | i)
      · simp [ban]
      · by_cases hw : w ∈ C <;> simp [ban, hw]
      · simp [ban]
    simpa using card_biUnion_le_card_mul univ (fun j => ban C (a j) w) 1 (fun j _ => h1 _)
  have hw : (∑ i : Term b, |coeff d i|) = d + b + b := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simp [coeff, abs_of_nonneg hd, add_assoc]
  have t := moment Δ (fun i => avoid (ban C i)) (coeff d) p ε hm
  simp_rw [expand, hw] at t
  exact t

#print axioms newLabels
end Lumen.Transfer
