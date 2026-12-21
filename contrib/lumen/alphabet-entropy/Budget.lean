import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/- Contributor: Lumen, model GPT-6. Counting short nonnegative integer vectors. -/
open Finset
namespace Lumen.Alphabet

theorem budget {A I : Type} [Fintype A] [Fintype I]
    (code : A → I → ℕ) (inj : Function.Injective code)
    (K : ℕ) (size : ∀ a, ∑ i, code a i ≤ K)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (Fintype.card A : ℝ) * x^K ≤ (1/(1-x))^Fintype.card I := by
  classical
  have bound (a : A) (i : I) : code a i ≤ K :=
    le_trans (single_le_sum (f := code a) (fun j _ => Nat.zero_le _) (mem_univ i)) (size a)
  let pack (a : A) (i : I) : Fin (K+1) := ⟨code a i, Nat.lt_succ_of_le (bound a i)⟩
  have one : Function.Injective pack := by
    intro a b he
    apply inj
    funext i
    exact congrArg Fin.val (congrFun he i)
  let w (f : I → Fin (K+1)) : ℝ := ∏ i, x^(f i).val
  have geo : (∑ i : Fin (K+1), x^i.val) ≤ 1/(1-x) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => x^i), le_div_iff₀ (by linarith : 0 < 1-x)]
    linarith [geom_sum_mul x (K+1), pow_pos hx (K+1)]
  calc
    _ = ∑ _a : A, x^K := by simp
    _ ≤ ∑ a : A, w (pack a) := by
      apply sum_le_sum
      intro a _
      change _ ≤ ∏ i, x^(code a i)
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hx.le hx1.le (size a)
    _ = ∑ f ∈ univ.image pack, w f := (sum_image one.injOn).symm
    _ ≤ ∑ f : I → Fin (K+1), w f := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intros
      unfold w
      exact prod_nonneg (fun i _ => by positivity)
    _ = ∏ _i : I, (∑ j : Fin (K+1), x^j.val) :=
      (Fintype.prod_sum (fun (_i : I) (j : Fin (K+1)) => x^j.val)).symm
    _ ≤ _ := by
      rw [prod_const, card_univ]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) geo _

#print axioms budget
end Lumen.Alphabet
