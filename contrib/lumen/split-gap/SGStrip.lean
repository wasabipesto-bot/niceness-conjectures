import LPRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.SplitGap
open Real Finset Lumen.CurvedUnits Lumen.FirstMass Lumen.FirstClean Lumen.LongPortions
open scoped Classical
variable {A B x y q u v : ℝ} {D H : Finset ℕ} {i b P Q : ℕ} {e : ℕ ⊕ ℕ} {w : Span}

def leftEdge : ℝ := (2/3-1/1000)^2
def rightEdge : ℝ := (2/3+1/1000)^3

def strip (x y : ℝ) := Icc ⌊x⌋₊ ⌊y⌋₊

theorem in_strip (hx : x ≤ (i:ℝ)) (hy : (i:ℝ) ≤ y) : i ∈ strip x y :=
  mem_Icc.mpr ⟨Nat.floor_le_of_le hx,Nat.le_floor hy⟩

theorem strip_bound (hx : 0 ≤ x) (hy : x ≤ y) : (#(strip x y):ℝ) ≤ y-x+2 := by
  have h := Nat.floor_mono hy
  rw [strip,Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [Nat.lt_floor_add_one x,Nat.floor_le (hx.trans hy)]

def seeds (B : ℝ) (D : Finset ℕ) :=
  (clean B D).filter fun e => B/8 ≤ (cubeDigit B e:ℝ) ∧
    Sum.elim (fun _ => (squareDigit B e:ℝ)+1 ≤ B*leftEdge)
      (fun _ => B*rightEdge ≤ (cubeDigit B e:ℝ)) e

theorem cube_lower (hb : 10000 ≤ B) (h : e ∈ pool B) :
    B/8-1 ≤ (cubeDigit B e:ℝ) := by
  have h0 : (cb B e).lo < (cubeDigit B e:ℝ)+1 := Nat.lt_floor_add_one _
  have hlo : B/8 ≤ (cb B e).lo := by
    cases e with
    | inl i =>
      have e1 := (bounds squares hb (inl_mem_disjSum.mp h)).low'
      rw [square_cube (by norm_num)] at e1
      exact le_trans (by linarith only) e1
    | inr i =>
      exact le_trans (by linarith only [hb]) (bounds cubes hb (inr_mem_disjSum.mp h)).low
  linarith only [h0,hlo]

end Lumen.SplitGap
end
