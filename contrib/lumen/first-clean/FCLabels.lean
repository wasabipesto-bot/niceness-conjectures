import FCPair

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstClean
open Real Finset Lumen.CurvedUnits Lumen.Moving Lumen.FirstMass
open scoped Classical
variable {n i j : ℕ} {q b A u v x y a r : ℝ}

def squareDigit (b : ℝ) (e : ℕ ⊕ ℕ) := digit (sq b e)
def cubeDigit (b : ℝ) (e : ℕ ⊕ ℕ) := digit (cb b e)

theorem digits {e : ℕ ⊕ ℕ} (hb : 10000 ≤ b) (hi : e ∈ pool b) :
    cubeDigit b e < squareDigit b e ∧ (squareDigit b e:ℝ) < b := by
  have h := good hb hi
  have hl : (squareDigit b e:ℝ) ≤ (sq b e).lo := Nat.floor_le h.square.nonneg
  exact ⟨gap h.cube h.separated,by linarith only [h.below,h.square.wide,hl]⟩

theorem separate {e f : ℕ ⊕ ℕ} (hb : 10000 ≤ b)
    (hi : e ∈ pool b) (hj : f ∈ pool b) (hne : e ≠ f) :
    squareDigit b e ≠ squareDigit b f ∧ cubeDigit b e ≠ cubeDigit b f := by
  cases e <;> cases f <;> simp only [pool,inl_mem_disjSum,inr_mem_disjSum] at hi hj
  · rename_i i j
    rcases lt_trichotomy i j with he|he|he
    · have h := before squares hb hi hj he
      exact ⟨h.1.ne,h.2.ne⟩
    · exact (hne (congrArg Sum.inl he)).elim
    have h := before squares hb hj hi he
    exact ⟨h.1.ne',h.2.ne'⟩
  · have h := split_order hb hi hj
    exact ⟨h.1.ne,h.2.ne⟩
  · have h := split_order hb hj hi
    exact ⟨h.1.ne',h.2.ne'⟩
  rename_i i j
  rcases lt_trichotomy i j with he|he|he
  · have h := before cubes hb hi hj he
    exact ⟨h.2.ne,h.1.ne⟩
  · exact (hne (congrArg Sum.inr he)).elim
  have h := before cubes hb hj hi he
  exact ⟨h.2.ne',h.1.ne'⟩

theorem unique_labels (hb : 10000 ≤ b) :
    Set.InjOn (squareDigit b) ↑(pool b) ∧ Set.InjOn (cubeDigit b) ↑(pool b) := by
  constructor
  · exact fun _ hi _ hj he => Classical.byContradiction fun hn => (separate hb hi hj hn).1 he
  exact fun _ hi _ hj he => Classical.byContradiction fun hn => (separate hb hi hj hn).2 he

end Lumen.FirstClean
end
