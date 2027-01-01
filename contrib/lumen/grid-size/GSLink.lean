import GSRecord
import WCRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridSize
open Real
variable {p Q b s : ℕ} {δ α ε N : ℝ}

open Finset Lumen.GridRows Lumen.WideCount Lumen.UniformTransfer

/-- Optional compatibility with #338 and #340. The two wide estimates are hypotheses. -/
theorem prefix_rows {M : ℝ} (hb : b = p*Q) (hb' : b = 10*s) (hδ : 0 < δ)
    (hq : (p:ℝ)^((7:ℝ)+δ) ≤ Q) (hα : 0 < α) (hs : minimum δ α ≤ s)
    (hM : 0 < M) (hg : startBase (GridSize.rate δ) ≤ b) (he : threshold M α ≤ b)
    (S : Finset ℕ)
    (ha : ∀ Z ⊆ range b, 7*s ≤ #Z → ∀ ξ : ℝ, 0 ≤ ξ → ξ < 1 →
      let f := share b Z (grid b p s) ξ
      α ≤ f (depth δ) / Endpoint.normalizer b (#Z) (depth δ) ∧
      increments b (#Z) (depth δ) s (GridSize.rate δ) M f) :
    let L := rows α (grid b p s) s
    0 < L ∧ α*grid b p s/(16*4^s) ≤ (L:ℝ) ∧ Cube.prefixCount p Q b s L S := by
  obtain ⟨_,hγ,_,ht,_,h5,_,hpos,hsize⟩ := sizes hb hb' hδ hq hα hs
  have hs' : 0 < s := lt_of_lt_of_le (by norm_num) (depth_cost hδ ht).2
  have hc := wide_lower hb' hs' h5 hγ hM hα hg he le_rfl ht ha
  exact ⟨hpos,hsize,input_two hb hb' hs' S hc⟩

end Lumen.GridSize
end
