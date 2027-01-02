import SGGuard

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SplitGap
open Real Finset Lumen.CurvedUnits Lumen.FirstMass Lumen.FirstClean Lumen.LongPortions
open scoped Classical
variable {A B x y q u v : ℝ} {D H : Finset ℕ} {i b P Q : ℕ} {e : ℕ ⊕ ℕ} {w : Span}

def exponent : ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ => 3/2) (fun _ => 2/3)
def fastIndex (B : ℝ) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim (fun i => squareDigit B (.inl i)) (fun i => cubeDigit B (.inr i))
def slowIndex (B : ℝ) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim (fun i => cubeDigit B (.inl i)) (fun i => squareDigit B (.inr i))
def spanAt (B : ℝ) : ℕ ⊕ ℕ → Span :=
  Sum.elim (fun i => sq B (.inl i)) (fun i => cb B (.inr i))

theorem initial_portion (h : Band q u v) (hb : 10000 ≤ B)
    (hi : i ∈ successful q B u v) :
    Portion q B (digit (block q B u i)) (digit (other q B u i)) (block q B u i) := by
  have hp : 0 < B := by linarith
  have hi' := (mem_filter.mp hi).1
  have c := subunit (full_piece h hp (rounded h (by linarith))) hp hi'
  have a := (bounds h hb hi).inner
  have he : digit (block q B u i) = start B u+i := by
    refine (Nat.floor_eq_iff a.fast.nonneg).mpr ?_
    rw [Nat.cast_add]
    exact ⟨a.left,by linarith only [a.right,a.fast.wide]⟩
  apply from_inside _ _ rfl
  · rw [he,Nat.cast_add]
    exact c
  · rw [he,Nat.cast_add]
    exact a

theorem start_pool (hb : 10000 ≤ B) (hi : e ∈ pool B) :
    Portion (exponent e) B (fastIndex B e) (slowIndex B e) (spanAt B e) := by
  cases e with
  | inl _ => exact initial_portion squares hb (inl_mem_disjSum.mp hi)
  | inr _ => exact initial_portion cubes hb (inr_mem_disjSum.mp hi)

theorem start_seeds (hb : (10000:ℝ) ≤ b) (hi : e ∈ seeds b D) :
    Guard (exponent e) b (fastIndex b e) (slowIndex b e) ∧
    Portion (exponent e) b (fastIndex b e) (slowIndex b e) (spanAt b e) ∧
    fastIndex b e ≠ slowIndex b e ∧ fastIndex b e ∉ D ∧ slowIndex b e ∉ D := by
  obtain ⟨hc,hlo,hside⟩ := mem_filter.mp hi
  obtain ⟨hm,hs,ht⟩ := mem_filter.mp hc
  obtain ⟨hlt,hu⟩ := digits hb hm
  have hu' : squareDigit b e < b := by exact_mod_cast hu
  have hsq : InRange b (squareDigit b e) :=
    ⟨hlo.trans (by exact_mod_cast hlt.le),by exact_mod_cast Nat.succ_le_of_lt hu'⟩
  have hcb : InRange b (cubeDigit b e) :=
    ⟨hlo,by exact_mod_cast Nat.succ_le_of_lt (hlt.trans hu')⟩
  refine ⟨?_,start_pool hb hm,?_⟩
  · cases e with
    | inl _ => exact ⟨hsq,hcb,Or.inl ⟨rfl,hside⟩⟩
    | inr _ => exact ⟨hcb,hsq,Or.inr ⟨rfl,hside⟩⟩
  cases e with
  | inl _ => exact ⟨hlt.ne',hs,ht⟩
  | inr _ => exact ⟨hlt.ne,ht,hs⟩

end Lumen.SplitGap
end
