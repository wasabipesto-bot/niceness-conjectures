import Weights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Bins
open Finset
open scoped BigOperators

def pass (k : ℕ) : ℝ := if k = 0 then 1 else 2 / 2^k
def miss (k : ℕ) : ℝ := if k = 0 then 1 else 0

theorem pass_unit (k : ℕ) : |pass k| ≤ 1 := by
  unfold pass
  split
  · simp
  next hn =>
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity), one_mul]
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k by omega)

theorem miss_unit (k : ℕ) : |miss k| ≤ 1 := by
  unfold miss
  split <;> simp

theorem single : Sep (fun a b : ℕ =>
    (if 0 < a ∧ 0 < b then (0:ℝ) else 1) / 2^(a+b)) := by
  convert (Sep.atom pass miss pass_unit miss_unit).half
    (Sep.atom miss pass miss_unit pass_unit) using 1
  funext a b
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num [pass, miss]
  · simp [pass, miss, hb.ne']
    ring
  · simp [pass, miss, ha.ne']
    ring
  · simp [pass, miss, ha.ne', hb.ne', ha, hb]

variable {D : Type} [DecidableEq D] {n m : ℕ}

def apart (x : Fin n → D) (y : Fin m → D) := ∀ i j, x i ≠ y j

def ok (U : Finset D) (x : Fin n → D) := Function.Injective x ∧ ∀ i, x i ∉ U

theorem seen (x : Fin n → D) (d : D) : 0 < count id x d ↔ ∃ i, x i = d := by
  simp [count, card_pos, Finset.Nonempty]

variable [Fintype D]
open scoped Classical

theorem conflict (x : Fin n → D) (y : Fin m → D) :
    (∏ d, if 0 < count id x d ∧ 0 < count id y d then (0:ℝ) else 1) =
      if apart x y then 1 else 0 := by
  split
  next ha =>
    refine prod_eq_one fun d _ => ite_eq_right ?_
    rintro ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := (seen _ _).mp hx
    obtain ⟨j, hj⟩ := (seen _ _).mp hy
    exact ha i j (hi.trans hj.symm)
  next ha =>
    unfold apart at ha
    push Not at ha
    obtain ⟨i, j, hij⟩ := ha
    exact prod_eq_zero (mem_univ (x i)) (ite_eq_left
      ⟨(seen _ _).mpr ⟨i, rfl⟩, (seen _ _).mpr ⟨j, hij.symm⟩⟩)

theorem signs : Sep (fun (x : Fin n → D) (y : Fin m → D) =>
    (if apart x y then (1:ℝ) else 0) / 2^(n+m)) := by
  have h := product (univ : Finset D) _ (fun d =>
    single.pull (fun x : Fin n → D => count id x d) (fun y : Fin m → D => count id y d))
  convert h using 1
  funext x y
  rw [prod_div_distrib, prod_pow_eq_pow_sum, total_two, conflict]

omit [Fintype D] [DecidableEq D] in
theorem allowed (U : Finset D) : Sep (fun (x : Fin n → D) (y : Fin m → D) =>
    (if ok U x then (1:ℝ) else 0) * (if ok U y then 1 else 0)) :=
  .atom _ _ (fun _ => by split <;> simp) (fun _ => by split <;> simp)

end Lumen.Bins
end
