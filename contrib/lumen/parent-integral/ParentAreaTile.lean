import PRRecord
import Mathlib.MeasureTheory.Integral.Prod

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentArea
open Finset Real MeasureTheory Lumen.PolyTest Lumen.ProductTest Lumen.Parent
open Lumen.Saving Lumen.DigitCenter
open scoped BigOperators Classical
variable {P b m i d : ℕ} {N ξ c γ : ℝ} {u a : Idx} {φ : ℝ × ℝ → ℂ} {z : ℝ × ℝ}

def side (P j : ℕ) : Set ℝ := Set.Ico ((j:ℝ)/P) ((j+1:ℝ)/P)

def tile (P : ℕ) (u : Idx) : Set (ℝ × ℝ) := side P u.1 ×ˢ side P u.2

theorem measurable_tile (P : ℕ) (u : Idx) : MeasurableSet (tile P u) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem area (hp : 0 < P) (u : Idx) : volume (tile P u) = ENNReal.ofReal (1/(P:ℝ)^2) := by
  have h (j : ℕ) : volume (side P j) = ENNReal.ofReal (1/(P:ℝ)) := by
    rw [side,volume_Ico,← sub_div,add_sub_cancel_left]
  rw [tile,Measure.volume_eq_prod,Measure.prod_prod,h,h,
    ← ENNReal.ofReal_mul (by positivity),div_mul_div_comm,one_mul,sq]

theorem mem_side (hp : 0 < P) {j : ℕ} {x : ℝ} :
    x ∈ side P j ↔ ⌊(P:ℝ)*x⌋ = (j:ℤ) := by
  have h : 0 < (P:ℝ) := by positivity
  rw [side,Set.mem_Ico,div_le_iff₀ h,lt_div_iff₀ h,Int.floor_eq_iff,Int.cast_natCast,mul_comm x]

theorem inside {j : ℕ} {x : ℝ} (hj : j < P) (hx : x ∈ side P j) :
    x ∈ Set.Ico (0:ℝ) 1 := by
  have hp : 0 < P := Nat.zero_lt_of_lt hj
  have hl : (j:ℝ)+1 ≤ P := by exact_mod_cast hj
  refine ⟨le_trans ?_ hx.1,hx.2.trans_le ?_⟩
  · positivity
  · exact (div_le_one (by positivity : 0 < (P:ℝ))).mpr hl

theorem in_square (hu : u ∈ nodes P) (hz : z ∈ tile P u) : InSquare z :=
  ⟨inside (mem_range.mp (mem_product.mp hu).1) hz.1,
    inside (mem_range.mp (mem_product.mp hu).2) hz.2⟩

theorem addressed (hp : 0 < P) (hz : z ∈ tile P u) : address P z = u := by
  simp only [address,(mem_side hp).mp hz.1,(mem_side hp).mp hz.2,
    Int.toNat_natCast,Prod.mk.eta]

theorem corner (hp : 0 < P) (u : Idx) : point P u ∈ tile P u := by
  have aux (j : ℕ) : (j:ℝ)/P ∈ side P j :=
    ⟨le_rfl,div_lt_div_of_pos_right (by linarith) (by positivity)⟩
  exact ⟨aux _,aux _⟩

end Lumen.ParentArea
end
