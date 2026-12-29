import DeepFit
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Deep
open Finset Niceness

variable {p Q i top start v L : ℕ} {A : Finset ℕ} {f : ℕ → ℕ}

/-- Count only actual letters, even if A contains other integers. -/
def Bins (p Q L : ℕ) (A : Finset ℕ) :=
  ∀ r < Q, L ≤ (A.filter fun d => d < p*Q ∧ d%Q = r).card

theorem children (hq : 0 < Q) (hb : Bins p Q L A) {W : Fin p → ℕ}
    (hs : Sweep p Q i v W) :
    L ≤ (univ.filter fun c => dig (p*Q) (W c) i ∈ A).card := by
  refine (hb _ (Nat.mod_lt (dig (p*Q) v i) hq)).trans ?_
  refine le_trans (card_le_card (t := (univ.filter fun c => dig (p*Q) (W c) i ∈ A).image
      (fun c => dig (p*Q) (W c) i)) ?_) card_image_le
  intro d hd
  obtain ⟨ha,hl,he⟩ := mem_filter.mp hd
  obtain ⟨c,hc,_⟩ := hs.full d hl he
  exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,hc.symm ▸ ha⟩,hc⟩

/-- valid i x is a condition on a state before revealing position i.
    The output counts terminal states, not just paths through a tree. -/
theorem grow (hp : 0 < p) (hq : 0 < Q) (hb : Bins p Q L A)
    {valid : ℕ → ℕ → Prop}
    (step : ∀ j, start ≤ j → j < top → ∀ x, valid j x →
      ∃ H : Fin p → ℕ, (∀ c, valid (j+1) (H c)) ∧
        Sweep p Q j (f x) (fun c => f (H c)))
    (n : ℕ) (hi : start ≤ i) (ht : i+n = top) (hv : valid i v) :
    ∃ S : Finset ℕ, L^n ≤ S.card ∧ ∀ y ∈ S, valid top y ∧
      f y ≡ f v [MOD (p*Q)^i] ∧ ∀ j, i ≤ j → j < top → dig (p*Q) (f y) j ∈ A := by
  induction n generalizing i v with
  | zero =>
    simp only [add_zero] at ht
    subst top
    exact ⟨{v},by simp,fun y hy => by
      obtain rfl := mem_singleton.mp hy
      exact ⟨hv,.rfl,fun j hj hj' => by omega⟩⟩
  | succ n ih =>
    obtain ⟨H,hv',hs⟩ := step i hi (by omega) v hv
    have ex (c) := ih (i := i+1) (by omega) (by omega) (hv' c)
    let T (c) := Classical.choose (ex c)
    have spec (c) := Classical.choose_spec (ex c)
    let U := univ.filter fun c => dig (p*Q) (f (H c)) i ∈ A
    have hu : L ≤ U.card := children hq hb hs
    have stable {c y} (hy : y ∈ T c) : dig (p*Q) (f y) i = dig (p*Q) (f (H c)) i :=
      digit_eq ((spec c).2 y hy).2.1 (by omega)
    have hd : (U : Set (Fin p)).PairwiseDisjoint T := by
      intro c _ d _ hne
      apply disjoint_left.mpr
      intro y hy hy'
      have he := (stable hy').symm.trans (stable hy)
      have hx := hs.full _ (Nat.mod_lt _ (Nat.mul_pos hp hq)) (hs.bin c)
      exact hne (hx.unique (y₁ := c) (y₂ := d) rfl he)
    refine ⟨U.biUnion T,?_,?_⟩
    · rw [card_biUnion hd,pow_succ']
      calc
        _ ≤ U.card * L^n := Nat.mul_le_mul_right _ hu
        _ = ∑ _c ∈ U, L^n := by rw [sum_const]; rfl
        _ ≤ _ := sum_le_sum (fun c _ => (spec c).1)
    · intro y hy
      obtain ⟨c,hc,hy⟩ := mem_biUnion.mp hy
      obtain ⟨hvalid,hlow,hrest⟩ := (spec c).2 y hy
      refine ⟨hvalid,(hlow.of_dvd (pow_dvd_pow _ (by omega))).trans (hs.lower c),?_⟩
      intro j hj hj'
      by_cases hj0 : j = i
      · rw [hj0,stable hy]
        exact (mem_filter.mp hc).2
      · exact hrest j (by omega) hj'

end Lumen.Deep
