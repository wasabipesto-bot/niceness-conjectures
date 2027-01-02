import FCLabels

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstClean
open Real Finset Lumen.CurvedUnits Lumen.Moving Lumen.FirstMass
open scoped Classical
variable {n i j : ℕ} {q b A u v x y a r : ℝ}

variable {D : Finset ℕ} {e : ℕ ⊕ ℕ}

def clean (b : ℝ) (D : Finset ℕ) :=
  (pool b).filter fun e => squareDigit b e ∉ D ∧ cubeDigit b e ∉ D

theorem allowed (hb : 10000 ≤ b) (hi : e ∈ clean b D)
    (hx : x ∈ Set.Ico (sq b e).lo (sq b e).hi) (hy : y ∈ Set.Ico (cb b e).lo (cb b e).hi) :
    ⌊y⌋₊ < ⌊x⌋₊ ∧ (⌊x⌋₊:ℝ) < b ∧ ⌊x⌋₊ ∉ D ∧ ⌊y⌋₊ ∉ D := by
  obtain ⟨hm,hd⟩ := mem_filter.mp hi
  have h := good hb hm
  rw [constant_digit h.square hx,constant_digit h.cube hy]
  exact ⟨(digits hb hm).1,(digits hb hm).2,hd⟩

theorem banned {f : ℕ ⊕ ℕ → ℕ} (h : Set.InjOn f ↑(pool b)) (D : Finset ℕ) :
    #((pool b).filter fun i => f i ∈ D) ≤ #D :=
  card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2)
    (fun _ hi _ hj => h (mem_filter.mp hi).1 (mem_filter.mp hj).1)

theorem loss (hb : 10000 ≤ b) (D : Finset ℕ) :
    #(first b) + #(second b) ≤ #(clean b D) + 2 * #D := by
  let X := (pool b).filter fun i => squareDigit b i ∈ D
  let Y := (pool b).filter fun i => cubeDigit b i ∈ D
  have sub : pool b ⊆ clean b D ∪ (X ∪ Y) := by
    intro i hi
    simp only [clean,X,Y,mem_union,mem_filter,hi,true_and]
    tauto
  have hc := (card_le_card sub).trans (card_union_le (clean b D) (X ∪ Y))
  have hx : #X ≤ #D := banned (unique_labels hb).1 D
  have hy : #Y ≤ #D := banned (unique_labels hb).2 D
  have hxy := card_union_le X Y
  rw [← card_disjSum]
  change #(pool b) ≤ _
  omega

theorem large (hb : threshold ≤ b) : 10000 ≤ b := by
  unfold threshold at hb
  linarith only [hb]

theorem clean_count (hb : threshold ≤ b) (hd : (#D:ℝ) ≤ 3/10*b) :
    15/1000*b ≤ (#(clean b D):ℝ) := by
  have he := loss (large hb) D
  have he' : (#(first b):ℝ) + (#(second b):ℝ) ≤ (#(clean b D):ℝ) + 2*(#D:ℝ) :=
    by exact_mod_cast he
  linarith only [he',before_exclusions hb,hd]

end Lumen.FirstClean
end
