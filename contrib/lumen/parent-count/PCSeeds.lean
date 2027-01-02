import PCAdvance

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentCount
open Real Finset Lumen.FirstClean Lumen.LongPortions Lumen.SplitGap Lumen.CurvedUnits
open Lumen.ChildMatch Lumen.SlowChildren
open scoped Classical
variable {q p : ℝ} {b B j i k T : ℕ} {D E F : Finset ℕ}
variable {X Y : Finset Node} {x y : Node}

open Lumen.FirstMass

def tags (q : ℝ) (b : ℕ) (D : Finset ℕ) :=
  (seeds b D).filter (fun e => exponent e = q)

def root (b : ℕ) (e : ℕ ⊕ ℕ) : Node :=
  ⟨fastIndex b e,slowIndex b e,spanAt b e,{fastIndex b e, slowIndex b e}⟩

def roots (q : ℝ) (b : ℕ) (D : Finset ℕ) := (tags q b D).image (root b)

theorem root_live (hb : (10000:ℝ) ≤ b) {e : ℕ ⊕ ℕ} (he : e ∈ tags q b D) :
    Live q b 1 (root b e) := by
  obtain ⟨hs,rfl⟩ := mem_filter.mp he
  obtain ⟨hg,hw,hn,_⟩ := start_seeds hb hs
  exact ⟨hg,hw,by simp [root,hn]⟩

theorem tag_inj (hb : (10000:ℝ) ≤ b) {e f : ℕ ⊕ ℕ}
    (he : e ∈ tags q b D) (hf : f ∈ tags q b D)
    (h : (root b e).P = (root b f).P ∨ (root b e).Q = (root b f).Q) : e = f := by
  obtain ⟨hs,ha⟩ := mem_filter.mp he
  obtain ⟨ht,hc⟩ := mem_filter.mp hf
  have hm := (mem_filter.mp (mem_filter.mp hs).1).1
  have hn := (mem_filter.mp (mem_filter.mp ht).1).1
  have hx : squareDigit b e = squareDigit b f → e = f := (unique_labels hb).1 hm hn
  have hy : cubeDigit b e = cubeDigit b f → e = f := (unique_labels hb).2 hm hn
  have hq := ha.trans hc.symm
  cases e <;> cases f
  · exact h.elim hx hy
  · norm_num [exponent] at hq
  · norm_num [exponent] at hq
  exact h.elim hy hx

theorem start_family (hb : (10000:ℝ) ≤ b) : Family q b 1 (roots q b D) := by
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact root_live hb he
  · intro x hx y hy he
    obtain ⟨e,he',rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf',rfl⟩ := mem_image.mp hy
    exact congrArg (root b) (tag_inj hb he' hf' (Or.inl he))
  intro x hx y hy he
  obtain ⟨e,he',rfl⟩ := mem_image.mp hx
  obtain ⟨f,hf',rfl⟩ := mem_image.mp hy
  exact congrArg (root b) (tag_inj hb he' hf' (Or.inr he))

theorem start_count (hb : threshold ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    ∃ q : ℝ, power q ∧ Family q b 1 (roots q b D) ∧ (b:ℝ)/200 ≤ (#(roots q b D):ℝ) := by
  have sub : seeds b D ⊆ tags (3/2) b D ∪ tags (2/3) b D := by
    intro e he
    cases e with
    | inl _ => exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨he,rfl⟩))
    | inr _ => exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨he,rfl⟩))
  have hb' := large hb
  have hr (q : ℝ) : #(roots q b D) = #(tags q b D) := by
    exact card_image_of_injOn (fun _ he _ hf h => tag_inj hb' he hf (Or.inl (congrArg Node.P h)))
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 : (#(seeds b D):ℝ) ≤ (#(roots (3/2) b D):ℝ) + #(roots (2/3) b D) := by
    rw [hr,hr]; exact_mod_cast h1
  by_cases hl : (b:ℝ)/200 ≤ (#(roots (3/2) b D):ℝ)
  · exact ⟨3/2,Or.inl rfl,start_family hb',hl⟩
  exact ⟨2/3,Or.inr rfl,start_family hb',by linarith only [hl,h2,count_seeds hb hd]⟩

end Lumen.ParentCount
end
