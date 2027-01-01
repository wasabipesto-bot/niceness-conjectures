import GRLetters
import GRSample

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridRows
open Finset Lumen.UniformTransfer Lumen.Endpoint Lumen.Full Lumen.Cube Lumen.NearVertex
open scoped Classical
variable {p Q b s x h y r L j k : ℕ} {t N ξ : ℝ} {E W Z : Finset ℕ}

theorem rows (hb : 8 ≤ b) (hp : 0 < p) (hd : p ∣ b) (hh : h < p^s) (r : ℕ)
    (hZ : Z ⊆ range b) (hz : 7*s ≤ #Z) (he : Disjoint Z E) (hw : Disjoint Z W)
    (hc : lowerCount b s L (density b p s)) :
    ∃ X : Finset ℕ, L ≤ #X ∧ ∀ x ∈ X, row p b s h r E W x := by
  have hb' : 1 < b := by omega
  obtain ⟨a,ha,hrep⟩ := origin hb' hp hd hh r
  let D := stride b p s
  let N := density b p s
  let ξ := (a:ℝ)/D
  have hD := stride_pos hb' hp s
  have hn : 0 < N := div_pos (by positivity) (by exact_mod_cast hD)
  have hξ : ξ < 1 := (div_lt_one (by exact_mod_cast hD : 0 < (D:ℝ))).mpr (by exact_mod_cast ha)
  have h0 : 0 ≤ ξ := div_nonneg (by positivity) (by positivity)
  let J := good b s Z N ξ
  have hJ : J ⊆ wide N ξ := filter_subset _ _
  refine ⟨J.image (liftRow a D),?_,?_⟩
  · rw [card_image_of_injOn ((lift_inj hn hξ hD).mono (show (↑J : Set ℤ) ⊆ ↑(wide N ξ) from hJ))]
    exact hc Z hZ hz ξ h0 hξ
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hwid,hpass⟩ := mem_filter.mp hi
  have heq := lift_eq (a:=a) (s:=s) hb' hp (nonneg hn hξ hwid)
  have hbounds := (mem_wide hn).mp hwid
  change sample ξ N i = _ at heq
  change event b s Z (sample ξ N i) at hpass
  rw [heq] at hbounds hpass
  obtain ⟨h1,h2⟩ := bounds hb' hbounds.1 hbounds.2
  obtain ⟨hclean,hsub⟩ := clean_word hb h1 h2 hpass
  exact ⟨(hrep i.toNat).1,h1,h2,(hrep i.toNat).2,hclean,
    Disjoint.mono_left hsub he,Disjoint.mono_left hsub hw⟩

end Lumen.GridRows
end
