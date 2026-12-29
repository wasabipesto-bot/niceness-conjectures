import Terms

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Lumen.Family
open scoped BigOperators Classical

variable {p R i j b : ℕ}

variable {α : Type} {f g h : α → ℝ}

/-- A change in a product of factors in [0,1] costs at most the sum of changes. -/
theorem variation (s : Finset α) (hg : ∀ a, 0 ≤ g a)
    (hgf : ∀ a, g a ≤ f a) (hf : ∀ a, f a ≤ 1) :
    (∏ a ∈ s, f a) - (∏ a ∈ s, g a) ∈
      Set.Icc 0 (∑ a ∈ s, (f a - g a)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let F := ∏ x ∈ s, f x
    let G := ∏ x ∈ s, g x
    have h₁ : 0 ≤ G := prod_nonneg fun x _ => hg x
    have h₂ : G ≤ 1 := prod_le_one₀ (fun x _ => hg x) (fun x _ => (hgf x).trans (hf x))
    have e : f a * F - g a * G = f a * (F-G) + (f a-g a)*G := by ring
    have hn : 0 ≤ f a - g a := sub_nonneg.mpr (hgf a)
    rw [prod_insert ha,prod_insert ha,sum_insert ha,e,add_comm (f a-g a)]
    exact ⟨add_nonneg (mul_nonneg ((hg a).trans (hgf a)) ih.1) (mul_nonneg hn h₁),
      add_le_add ((mul_le_of_le_one_left ih.1 (hf a)).trans ih.2)
        (mul_le_of_le_one_right hn h₂)⟩

/-- c a * h a is the actual one-step change at a.
    Only the other factors can cause a first-order error at a. -/
theorem remainder (s : Finset α) (c : α → ℝ) (e : ℝ)
    (hg : ∀ a, 0 ≤ g a) (hgf : ∀ a, g a ≤ f a) (hfh : ∀ a, f a ≤ h a)
    (hh : ∀ a, h a ≤ 1) (he : ∀ a, h a - g a ≤ e)
    (hc : ∀ a, c a * h a = f a - g a) :
    (∑ a ∈ s, c a) * (∏ a ∈ s, h a) - ((∏ a ∈ s, f a) - ∏ a ∈ s, g a) ∈
      Set.Icc 0 ((∑ a ∈ s, (f a - g a)) * ((#s : ℝ)-1) * e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let H := ∏ x ∈ s, h x
    let F := ∏ x ∈ s, f x
    let G := ∏ x ∈ s, g x
    let C := ∑ x ∈ s, c x
    let D := ∑ x ∈ s, (f x - g x)
    have hd : F-G ∈ Set.Icc 0 D := variation s hg hgf (fun x => (hfh x).trans (hh x))
    have ht := variation s hg (fun x => (hgf x).trans (hfh x)) hh
    have hu : H-G ≤ (#s:ℝ)*e := ht.2.trans (by
      simpa using sum_le_card_nsmul s (fun x => h x - g x) e (fun x _ => he x))
    have hc' : (c a+C)*(h a*H)-(f a*F-g a*G) =
        h a*(C*H-(F-G)) + (h a-f a)*(F-G) + (f a-g a)*(H-G) := by
      rw [add_mul, ← mul_assoc (c a), hc a]
      ring
    have hu₁ : h a*(C*H-(F-G)) ≤ D*((#s:ℝ)-1)*e :=
      (mul_le_of_le_one_left ih.1 (hh a)).trans ih.2
    have hu₂ : (h a-f a)*(F-G) ≤ e*D :=
      mul_le_mul ((sub_le_sub (le_refl (h a)) (hgf a)).trans (he a)) hd.2 hd.1
        ((sub_nonneg.mpr ((hgf a).trans (hfh a))).trans (he a))
    have hu₃ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hgf a))
    rw [sum_insert ha,sum_insert ha,prod_insert ha,prod_insert ha,prod_insert ha,hc',
      card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    constructor
    · exact add_nonneg (add_nonneg
        (mul_nonneg (((hg a).trans (hgf a)).trans (hfh a)) ih.1)
        (mul_nonneg (sub_nonneg.mpr (hfh a)) hd.1))
        (mul_nonneg (sub_nonneg.mpr (hgf a)) ht.1)
    · refine (add_le_add (add_le_add hu₁ hu₂) hu₃).trans ?_
      unfold D
      exact le_of_eq (by ring)

end Lumen.Moving
end
