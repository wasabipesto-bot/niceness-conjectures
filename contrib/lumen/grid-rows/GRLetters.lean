import GRPlaces
import Product

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridRows
open Finset Lumen.UniformTransfer Lumen.Endpoint Lumen.Full Lumen.Cube Lumen.NearVertex
open scoped Classical
variable {p Q b s x h y r L j k : ℕ} {t N ξ : ℝ} {E W Z : Finset ℕ}

open Lumen.CleanStep

theorem word_size (hb : 8 ≤ b) (hx : b^s ≤ 2*x) (hx' : x < b^s) :
    (leftWord b x s).length = 2*s := by
  change (headBlock b x s 2 ++ headBlock b x s 3).length = _
  rw [List.length_append,head_size (by omega) (by decide) (by omega) hx hx',
    head_size (by omega) (by decide) (by omega) hx hx',two_mul]

theorem word_mem (hb : 8 ≤ b) (hx : b^s ≤ 2*x) (hx' : x < b^s) (i : Fin (2*s)) :
    ∃ a ∈ leftWord b x s, (a:ℤ) = written b s ((x:ℝ)/b^s) i := by
  have hj : s-1-i.val/2 < s := by omega
  rw [written]
  change ∃ a ∈ headBlock b x s 2 ++ headBlock b x s 3, _
  split
  · exact ⟨_,List.mem_append_left _ (List.getElem_mem _),
      leading (by omega) (by decide) (by omega) hx hx' hj⟩
  · exact ⟨_,List.mem_append_right _ (List.getElem_mem _),
      leading (by omega) (by decide) (by omega) hx hx' hj⟩

theorem clean_word (hb : 8 ≤ b) (hx : b^s ≤ 2*x) (hx' : x < b^s)
    (ha : event b s Z ((x:ℝ)/b^s)) :
    (leftWord b x s).Nodup ∧ (leftWord b x s).toFinset ⊆ Z := by
  let : NeZero b := ⟨by omega⟩
  have ht : 0 ≤ (x:ℝ)/b^s := by positivity
  obtain ⟨hs,hc⟩ := (event_iff ht).mp ha
  have hsub : letters b s (full b s ((x:ℝ)/b^s)) ⊆ (leftWord b x s).toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,he⟩ := word_mem hb hx hx' i
    rw [← read_eq ht] at he
    exact List.mem_toFinset.mpr (Int.ofNat_inj.mp he ▸ hv)
  have hl := word_size hb hx hx'
  have eq := eq_of_subset_of_card_le hsub
    ((List.toFinset_card_le _).trans (hl.trans hc.symm).le)
  rw [eq] at hs hc
  refine ⟨?_,hs⟩
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦leftWord b x s⟧)).mp
    (hc.trans hl.symm)

end Lumen.GridRows
end
