import Counting

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Matched
open Finset

variable {α : Type*} {Ω : Finset α} {W : α → Finset ℕ} {C B : Finset ℕ}
    {p k : ℕ}

/-- The exterior background is a uniform sample from the complement C
of the completed low list. We use only these consequences of uniformity. -/
structure MatchedLaw (Ω : Finset α) (W : α → Finset ℕ) (C : Finset ℕ) (k : ℕ) : Prop where
  sel : Sample Ω W C k
  rest : Sample Ω (fun w => C \ W w) C (C.card-k)
  low : 50*C.card ≤ 1000*k
  high : 1000*k ≤ 64*C.card

def Typical (C B : Finset ℕ) (p : ℕ) :=
  B ⊆ C ∧ 798*p ≤ 1000*B.card ∧ 1000*B.card ≤ 802*p

/-- Count T₀ in the exterior part B of a bin. -/
def bad (Ω : Finset α) (W : α → Finset ℕ) (B : Finset ℕ) (p : ℕ) :=
  Ω.filter fun w => 1000*(B ∩ W w).card < 30*p ∨ 56*p < 1000*(B ∩ W w).card

theorem one_bin [DecidableEq α] (law : MatchedLaw Ω W C k)
    (hp : 0 < p) (hb : Typical C B p) :
    (bad Ω W B p).card * 200^(p/1000) ≤ 2 * Ω.card * 199^(p/1000) := by
  obtain ⟨hsub,bl,bu⟩ := hb
  let F := Ω.filter fun w => 1000*(B ∩ W w).card < 30*p
  let G := Ω.filter fun w => 56*p < 1000*(B ∩ W w).card
  have hlo : F.card * 200^(p/1000) ≤ Ω.card * 199^(p/1000) := by
    apply tail (B := B) (r := 950) (d := 767*p) law.rest
      (by have := law.low; omega) (by decide) hsub (by omega) (by omega) (filter_subset _ _)
    intro w hw
    have h := (mem_filter.mp hw).2
    rw [← inter_sdiff_assoc,inter_eq_left.mpr hsub]
    have := card_sdiff_add_card_inter B (W w)
    omega
  have hhi : G.card * 200^(p/1000) ≤ Ω.card * 199^(p/1000) := by
    apply tail (B := B) (d := 55*p) law.sel law.high (by decide)
      hsub (by omega) (by omega) (filter_subset _ _)
    intro w hw
    have h := (mem_filter.mp hw).2
    omega
  have he : bad Ω W B p = F ∪ G := by
    ext w
    simp [bad,F,G,and_or_left]
  rw [he]
  apply (Nat.mul_le_mul_right _ (card_union_le F G)).trans
  rw [add_mul,two_mul,add_mul]
  exact Nat.add_le_add hlo hhi

/-- Simultaneously for every bin, conditional on matching the fixed root.
The bound does not depend on the number of window positions. -/
theorem all_bins [DecidableEq α] (law : MatchedLaw Ω W C k) (hp : 0 < p)
    (Q : ℕ) (bins : ℕ → Finset ℕ) (hb : ∀ i < Q, Typical C (bins i) p) :
    ((range Q).biUnion fun i => bad Ω W (bins i) p).card * 200^(p/1000) ≤
      Q * (2 * Ω.card * 199^(p/1000)) := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _i ∈ range Q, 2 * Ω.card * 199^(p/1000) :=
      sum_le_sum fun i hi => one_bin law hp (hb i (mem_range.mp hi))
    _ = _ := by simp

/-- Convert a successful exterior count into both of the paper's bounds.
J is a full bin, C is the exterior and T \ E = W. -/
theorem margins {J T : Finset ℕ} {w : α} (hw : w ∈ Ω)
    (hj : J.card = p) (hb : Typical C (J ∩ C) p) (ht : C ∩ T = W w)
    (ok : w ∉ bad Ω W (J ∩ C) p) :
    3*p ≤ 100*(J ∩ W w).card ∧ 100*(J ∩ T).card ≤ 26*p := by
  have h : J ∩ C ∩ W w = J ∩ T ∩ C := by
    rw [← ht]
    ext x
    simp only [mem_inter]
    tauto
  have g : J ∩ W w = J ∩ T ∩ C := by rw [← ht,inter_assoc,inter_comm C T]
  have hsub : (J ∩ T) \ C ⊆ J \ C := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
  simp only [bad,mem_filter,hw,true_and,h] at ok
  rw [g]
  have := hb.2.1
  have h₁ := card_sdiff_add_card_inter (J ∩ T) C
  have h₂ := card_sdiff_add_card_inter J C
  have h₃ := card_le_card hsub
  omega

end Lumen.Matched
