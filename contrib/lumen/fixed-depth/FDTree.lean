import FDScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FixedDepth
open Real Finset Lumen.FirstMass Lumen.FirstClean Lumen.ParentCount Lumen.CurvedUnits
open scoped Classical
variable {q : ℝ} {b j n T : ℕ} {D : Finset ℕ} {x : Node}

def level (q : ℝ) (b : ℕ) (D : Finset ℕ) : ℕ → Finset Node
  | 0 => ∅
  | 1 => roots q b D
  | j+2 => advance q (b^(j+1)) b D (level q b D (j+1))

theorem level_one : level q b D 1 = roots q b D := rfl

theorem level_step (hj : 1 ≤ j) :
    level q b D (j+1) = advance q (b^j) b D (level q b D j) := by
  cases j with
  | zero => omega
  | succ _ => rfl

theorem original (hx : x ∈ level q b D 1) :
    ∃ e ∈ tags q b D, root b e = x := mem_image.mp hx

theorem previous (hj : 1 ≤ j) (hx : x ∈ level q b D (j+1)) :
    ∃ y ∈ level q b D j, ∃ i, Edge q (b^j) b D y i ∧ nextNode q (b^j) b y i = x := by
  rw [level_step hj] at hx
  exact in_advance hx

theorem all_nodes {R : ℕ → Node → Prop}
    (init : ∀ e ∈ tags q b D, R 1 (root b e))
    (step : ∀ k, 1 ≤ k → ∀ y ∈ level q b D k, R k y →
      ∀ i, Edge q (b^k) b D y i → R (k+1) (nextNode q (b^k) b y i))
    (hx : x ∈ level q b D j) : R j x := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero => simp [level] at hx
  | one =>
    obtain ⟨e,he,rfl⟩ := original hx
    exact init e he
  | more k _ ih =>
    obtain ⟨y,hy,i,hi,rfl⟩ := previous (by omega) hx
    exact step _ (by omega) y hy (ih hy) i hi

end Lumen.FixedDepth
end
