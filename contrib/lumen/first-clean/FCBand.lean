import FCUnit

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstClean
open Real Finset Lumen.CurvedUnits Lumen.Moving Lumen.FirstMass
open scoped Classical
variable {n i j : ℕ} {q b A u v x y a r : ℝ}

def block (q b u : ℝ) (i : ℕ) := portion q b ((start b u:ℝ)+i)
def other (q b u : ℝ) (i : ℕ) := rise q b (block q b u i)

theorem height_mono (hq : power q) (hp : 0 < b) (hx : 0 ≤ x) (he : x ≤ y) :
    height q b x ≤ height q b y := by
  have hn : 0 ≤ q := by rcases hq with rfl|rfl <;> norm_num
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hx hp.le) (div_le_div_of_nonneg_right he hp.le) hn) hp.le

structure Bounds (q b u v : ℝ) (i : ℕ) : Prop where
  inner : Inside q b ((start b u:ℝ)+i) (block q b u i)
  low : b*u ≤ (block q b u i).lo
  high : (block q b u i).hi ≤ b*v
  low' : b*u^q ≤ (other q b u i).lo
  high' : (other q b u i).hi ≤ b*v^q

theorem bounds (h : Band q u v) (hb : 10000 ≤ b) (hi : i ∈ successful q b u v) :
    Bounds q b u v i := by
  have hp : 0 < b := by linarith
  have r := rounded h (by linarith : 20 ≤ b)
  obtain ⟨hi',hl⟩ := mem_filter.mp hi
  have c := subunit (full_piece h hp r) hp hi'
  have a : Inside q b ((start b u:ℝ)+i) (block q b u i) :=
    contained c hb (Nat.cast_add (R:=ℝ) (start b u) i).symm hl
  have ll := (r.low.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))).trans a.left
  have hi1 : (i:ℝ)+1 ≤ units b u v := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi'))
  have hh : (block q b u i).hi ≤ b*v :=
    a.right.trans (by linarith only [hi1,r.high])
  refine ⟨a,ll,hh,?_,?_⟩
  · rw [← height_at q u hp]
    exact height_mono h.exponent hp (mul_nonneg hp.le (by linarith only [h.lo])) ll
  rw [← height_at q v hp]
  exact height_mono h.exponent hp (by linarith only [a.fast.nonneg,a.fast.wide]) hh

theorem before (h : Band q u v) (hb : 10000 ≤ b)
    (hi : i ∈ successful q b u v) (hj : j ∈ successful q b u v) (he : i < j) :
    digit (block q b u i) < digit (block q b u j) ∧
    digit (other q b u i) < digit (other q b u j) := by
  have ci := (bounds h hb hi).inner
  have cj := (bounds h hb hj).inner
  have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt he)
  have h1 : (block q b u i).hi ≤ (block q b u j).lo :=
    ci.right.trans (le_trans (by linarith only [hij]) cj.left)
  have hz : 0 ≤ (block q b u i).hi := by linarith only [ci.fast.nonneg,ci.fast.wide]
  exact ⟨ordered ci.fast cj.fast h1,
    ordered ci.slow cj.slow (height_mono h.exponent (by linarith) hz h1)⟩

end Lumen.FirstClean
end
