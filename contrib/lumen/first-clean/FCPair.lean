import FCBand

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstClean
open Real Finset Lumen.CurvedUnits Lumen.Moving Lumen.FirstMass
open scoped Classical
variable {n i j : ℕ} {q b A u v x y a r : ℝ}

def pool (b : ℝ) := (first b).disjSum (second b)

def sq (b : ℝ) : ℕ ⊕ ℕ → Span :=
  Sum.elim (block (3/2) b ((1/2)^2)) (other (2/3) b ((2/3)^3))

def cb (b : ℝ) : ℕ ⊕ ℕ → Span :=
  Sum.elim (other (3/2) b ((1/2)^2)) (block (2/3) b ((2/3)^3))

structure Good (b : ℝ) (s t : Span) : Prop where
  square : Fits s
  cube : Fits t
  below : s.hi ≤ b
  separated : t.lo+1 ≤ s.lo

theorem left_good (hb : 10000 ≤ b) (hi : i ∈ first b) :
    Good b (sq b (.inl i)) (cb b (.inl i)) := by
  have hp : 0 < b := by linarith
  have h := bounds squares hb hi
  have he := slow squares hp le_rfl (le_trans (by linarith only [h.inner.fast.wide]) h.high) h.low
  rw [height_at _ _ hp,square_cube (by norm_num)] at he
  refine ⟨h.inner.fast,h.inner.slow,h.high.trans ?_,?_⟩
  · linarith only [hb]
  change height (3/2) b (block (3/2) b ((1/2)^2) i).lo+1 ≤ (block (3/2) b ((1/2)^2) i).lo
  linarith only [hb,he]

theorem right_good (hb : 10000 ≤ b) (hi : i ∈ second b) :
    Good b (sq b (.inr i)) (cb b (.inr i)) := by
  have hp : 0 < b := by linarith
  have h := bounds cubes hb hi
  have he := slow cubes hp h.low le_rfl (le_trans (by linarith only [h.inner.fast.wide]) h.high)
  rw [height_at _ _ hp,cube_square (by norm_num)] at he
  refine ⟨h.inner.slow,h.inner.fast,h.high'.trans ?_,?_⟩
  · rw [cube_square (by norm_num)]
    linarith only [hb]
  change (block (2/3) b ((2/3)^3) i).lo+1 ≤ height (2/3) b (block (2/3) b ((2/3)^3) i).lo
  linarith only [hb,he]

theorem good {e : ℕ ⊕ ℕ} (hb : 10000 ≤ b) (hi : e ∈ pool b) :
    Good b (sq b e) (cb b e) := by
  cases e with
  | inl _ => exact left_good hb (inl_mem_disjSum.mp hi)
  | inr _ => exact right_good hb (inr_mem_disjSum.mp hi)

theorem split_order (hb : 10000 ≤ b) (hi : i ∈ first b) (hj : j ∈ second b) :
    digit (sq b (.inl i)) < digit (sq b (.inr j)) ∧
    digit (cb b (.inl i)) < digit (cb b (.inr j)) := by
  have l := bounds squares hb hi
  have r := bounds cubes hb hj
  have h1 := l.high'
  have h2 := r.low'
  rw [square_cube (by norm_num)] at h1
  rw [cube_square (by norm_num)] at h2
  exact ⟨ordered l.inner.fast r.inner.slow (l.high.trans h2),
    ordered l.inner.slow r.inner.fast (h1.trans r.low)⟩

end Lumen.FirstClean
end
