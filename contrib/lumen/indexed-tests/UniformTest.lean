import AbsoluteDrift

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Indexed
open Finset Lumen.Law Lumen.Adjacent Lumen.Family Lumen.Moving
open scoped BigOperators Classical

variable {p R j s n i l t : ℕ} [NeZero p] [NeZero R]

variable {α : Type} (S : Finset α) (keep : α → Prop)

def item (a : Fin S.card) := (S.equivFin.symm a).val

def weight (a : Fin S.card) : ℝ := if keep (item S a) then 1/(S.card : ℝ) else 0

theorem expand (f : α → ℝ) : ∑ a, f (item S a) = ∑ x ∈ S, f x := by
  exact (S.equivFin.symm.sum_comp (fun a => f a.val)).trans (sum_coe_sort S f)

theorem fraction (P : α → Prop) [DecidablePred P] :
    (∑ a, weight S keep a * (if P (item S a) then 1 else 0)) =
    ((S.filter fun x => keep x ∧ P x).card : ℝ) / S.card := by
  rw [← sum_boole, div_eq_mul_inv, sum_mul]
  rw [← expand S (fun x => (if keep x ∧ P x then (1:ℝ) else 0)*(S.card : ℝ)⁻¹)]
  apply sum_congr rfl
  intro a _
  by_cases h : keep (item S a) <;> by_cases e : P (item S a) <;> simp [weight,h,e]

theorem mass : ∑ a, weight S keep a = ((S.filter keep).card : ℝ)/S.card := by
  simpa using fraction S keep (fun _ => True)

theorem subprob : ∑ a, weight S keep a ≤ 1 := by
  rw [mass]
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  · rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr h : 0 < (S.card:ℝ)),one_mul]
    exact_mod_cast card_filter_le _ _

variable (digits : α → Fin n → Letter p R) (deadline : ℕ) (weighted : Bool)

/-- Keep the size of the original population as denominator, even after deletion. -/
def uniform : Test p R where
  arity := n
  atoms := S.card
  w := weight S keep
  pos := fun a => by unfold weight; split <;> positivity
  sub := subprob S keep
  digits := fun a => digits (item S a)
  due := fun _ => deadline
  weightedCenter := weighted

theorem read_value (d : Path p R) (j : ℕ) :
    value (uniform S keep digits deadline weighted) j d =
      ((S.filter fun x => keep x ∧ ∀ q, fresh d (2*min j deadline) (digits x q)).card : ℝ) /
        S.card := by
  have h := fraction S keep (fun x => ∀ q, digits x q ∈ history j d deadline)
  simp only [history, mem_filter,mem_univ,true_and] at h
  refine Eq.trans ?_ h
  unfold Moving.value
  refine sum_congr rfl fun a _ => ?_
  have eq : alive (uniform S keep digits deadline weighted) j d a ↔
      ∀ q, fresh d (2*min j deadline) (digits (item S a) q) :=
    ⟨fun hx q => (mem_filter.mp (hx q)).2, fun hx q => mem_filter.mpr ⟨mem_univ _,hx q⟩⟩
  rw [if_congr eq rfl rfl]
  rfl

omit [NeZero p] [NeZero R] in
theorem distinct (h : ∀ x, keep x → Function.Injective (digits x)) :
    Tuple.distinct (uniform S keep digits deadline weighted) := by
  intro a ha
  exact h _ (by by_contra hh; simp [uniform,weight,hh] at ha)

open Lumen.Absolute (ChargeBound)

omit [NeZero p] [NeZero R] in
theorem compare {M N : ℝ} {z : Test p R} (h : ChargeBound z M) (hm : M ≤ N) :
    ChargeBound z N :=
  ⟨h.1.trans hm,fun q y => (h.2 q y).trans (div_le_div_of_nonneg_right hm (by positivity))⟩

omit [NeZero R] in
theorem counted {c : ℕ} (hS : S.Nonempty)
    (h : ∀ q y, #(S.filter fun x => keep x ∧ y = digits x q)*p ≤ c*S.card) :
    ChargeBound (uniform S keep digits deadline weighted) c := by
  refine ⟨by positivity,?_⟩
  intro q y
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hs : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  refine le_trans (le_of_eq ?_) ((fraction S keep (fun x => y = digits x q)).le.trans ?_)
  · refine sum_congr rfl fun a _ => ?_
    by_cases e : y = digits (item S a) q <;> simp [uniform,e]
  rw [div_le_div_iff₀ hs hp]
  exact_mod_cast h q y

end Lumen.Indexed
end
