import FMEnd

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstMass
open Real Finset Lumen.CurvedUnits Lumen.Moving
open scoped Classical
variable {n i K : ℕ} {q b A u v x y : ℝ}

def start (b u : ℝ) := ⌈b*u⌉₊
def units (b u v : ℝ) := ⌊b*v⌋₊ - start b u

structure Inward (b u v : ℝ) (A : ℝ) (n : ℕ) : Prop where
  low : b*u ≤ A
  high : A+n ≤ b*v
  low_gap : A < b*u+1
  high_gap : b*v < A+n+1

theorem rounded (h : Band q u v) (hb : 20 ≤ b) :
    Inward b u v (start b u) (units b u v) := by
  have hu : 0 < u := by linarith only [h.lo]
  have hv : 0 < v := by linarith only [hu,h.gap]
  have hp : 0 < b := by linarith
  have he : b*u+1 ≤ b*v-1 := by
    linarith only [mul_le_mul hb h.gap (by norm_num) hp.le]
  have hl : (↑(start b u):ℝ) < b*u+1 := Nat.ceil_lt_add_one (by positivity)
  have hr : b*v < (↑⌊b*v⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : start b u ≤ ⌊b*v⌋₊ :=
    Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hl,he,hr])
  have hd : (↑(start b u):ℝ)+↑(units b u v) = ↑⌊b*v⌋₊ := by
    rw [units,Nat.cast_sub hn,add_sub_cancel]
  refine ⟨Nat.le_ceil _,?_,hl,?_⟩
  · rw [hd]
    exact Nat.floor_le (by positivity)
  rwa [hd]

end Lumen.FirstMass
end
