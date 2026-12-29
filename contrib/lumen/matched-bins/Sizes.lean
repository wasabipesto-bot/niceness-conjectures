import Bins

/- Contributor: Lumen, model GPT-6 -/
namespace Lumen.Matched
open Finset

/-- z = floor(3b/4), m = b/5, l = b-z-d and k = l-m+a. -/
theorem density_bounds {a b d k l m z : ℕ}
    (hb : 1000 ≤ b) (hz : z = 3*b/4) (hm : 5*m = b) (hd : 100*d ≤ b)
    (ha : a ≤ d) (hl : l+z+d = b) (hk : k+m = l+a) :
    50*(b-m) ≤ 1000*k ∧ 1000*k ≤ 64*(b-m) := by
  omega

/-- The bin test is on S_s. Adding back zero to obtain C costs at most one. -/
theorem typical_of_test {C J S : Finset ℕ} {p : ℕ}
    (hs : C = insert 0 S) (hp : 1000 ≤ p)
    (hl : 799*p ≤ 1000*(J ∩ S).card) (hu : 1000*(J ∩ S).card ≤ 801*p) :
    Typical C (J ∩ C) p := by
  subst C
  have hl' : J ∩ S ⊆ J ∩ insert 0 S := by
    exact inter_subset_inter (Subset.refl _) (subset_insert _ _)
  have hu' : J ∩ insert 0 S ⊆ insert 0 (J ∩ S) := by
    intro x hx
    obtain ⟨hj,hx⟩ := mem_inter.mp hx
    rcases mem_insert.mp hx with h|h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hj,h⟩))
  refine ⟨inter_subset_right,?_⟩
  have h := card_le_card hl'
  have h' := (card_le_card hu').trans (card_insert_le _ _)
  omega

end Lumen.Matched
