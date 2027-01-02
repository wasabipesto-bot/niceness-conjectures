import SGStrip

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SplitGap
open Real Finset Lumen.CurvedUnits Lumen.FirstMass Lumen.FirstClean Lumen.LongPortions
open scoped Classical
variable {A B x y q u v : ℝ} {D H : Finset ℕ} {i b P Q : ℕ} {e : ℕ ⊕ ℕ} {w : Span}

def nearSquare (B : ℝ) := strip (B*leftEdge-1) (B*(2/3)^2)
def nearCube (B : ℝ) := strip (B*(2/3)^3-1) (B*rightEdge)
def bottom (B : ℝ) := strip (B/8-1) (B/8)

theorem covering (hb : 10000 ≤ B) (D : Finset ℕ) :
    clean B D ⊆ seeds B D ∪ ((pool B).filter (fun e => squareDigit B e ∈ nearSquare B) ∪
      (pool B).filter (fun e => cubeDigit B e ∈ nearCube B ∪ bottom B)) := by
  intro e he
  have h := (mem_filter.mp he).1
  rw [mem_union,mem_union,mem_filter,mem_filter,mem_union]
  by_cases hc : B/8 ≤ (cubeDigit B e:ℝ)
  · cases e with
    | inl i =>
      by_cases h1 : (squareDigit B (.inl i):ℝ)+1 ≤ B*leftEdge
      · exact Or.inl (mem_filter.mpr ⟨he,hc,h1⟩)
      have f := bounds squares hb (inl_mem_disjSum.mp h)
      have ht : (squareDigit B (.inl i):ℝ) ≤ (block (3/2) B ((1/2)^2) i).lo :=
        Nat.floor_le f.inner.fast.nonneg
      exact Or.inr (Or.inl ⟨h,in_strip (by linarith only [h1])
        (by linarith only [f.inner.fast.wide,f.high,ht])⟩)
    | inr i =>
      by_cases h1 : B*rightEdge ≤ (cubeDigit B (.inr i):ℝ)
      · exact Or.inl (mem_filter.mpr ⟨he,hc,h1⟩)
      have hl := (bounds cubes hb (inr_mem_disjSum.mp h)).low
      have ht : (block (2/3) B ((2/3)^3) i).lo < (cubeDigit B (.inr i):ℝ)+1 :=
        Nat.lt_floor_add_one _
      exact Or.inr (Or.inr ⟨h,Or.inl (in_strip (by linarith only [hl,ht]) (le_of_not_ge h1))⟩)
  exact Or.inr (Or.inr ⟨h,Or.inr (in_strip (cube_lower hb h) (le_of_not_ge hc))⟩)

theorem cost (hb : 10000 ≤ B) (D : Finset ℕ) :
    (#(clean B D):ℝ) ≤ #(seeds B D) + B/200 := by
  have m := (card_le_card (covering hb D)).trans (card_union_le _ _)
  have h1 := (card_union_le _ _).trans (Nat.add_le_add
    (banned (unique_labels hb).1 (nearSquare B))
    ((banned (unique_labels hb).2 (nearCube B ∪ bottom B)).trans (card_union_le _ _)))
  have hr : (#(clean B D):ℝ) ≤ #(seeds B D) +
      ((#(nearSquare B):ℝ) + (#(nearCube B) + (#(bottom B):ℝ))) := by
    exact_mod_cast m.trans (Nat.add_le_add_left h1 _)
  unfold nearSquare nearCube bottom leftEdge rightEdge at hr
  have bound (a c : ℝ) (ha : 0 ≤ a) (hc : a ≤ c) :=
    strip_bound ha hc
  linarith only [hr,hb,
    bound (B*(2/3-1/1000)^2-1) (B*(2/3)^2) (by linarith) (by linarith),
    bound (B*(2/3)^3-1) (B*(2/3+1/1000)^3) (by linarith) (by linarith),
    bound (B/8-1) (B/8) (by linarith) (by linarith)]

theorem count_seeds (hb : threshold ≤ B) (hd : (#D:ℝ) ≤ 3/10*B) :
    B/100 ≤ (#(seeds B D):ℝ) := by
  linarith only [cost (large hb) D,clean_count hb hd]

end Lumen.SplitGap
end
