import LPShape

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.LongPortions
open Lumen.ChildRepeats
open Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {K P Q b i j r u v : ℕ} {D H : Finset ℕ} {w : Span}

structure Trim (q B : ℝ) (b P u v : ℕ) (w : Span) : Prop where
  ordered : u ≤ v
  stop : v ≤ b
  left : b*w.lo ≤ origin P b u
  right : origin P b v ≤ b*w.hi
  length : b*depth (localSlope q B w)-2 ≤ (v:ℝ)-u

theorem trim (w0 : Portion q B P Q w) (hb : 4 ≤ b) :
    Trim q B b P (beginAt b P w) (endAt b P w) w := by
  have hp := Nat.cast_nonneg (α:=ℝ) b
  have h1 := mul_nonneg hp (sub_nonneg.mpr w0.left)
  have h2 := mul_nonneg hp (sub_nonneg.mpr (w0.left.trans w0.order))
  have hl : b*(w.lo-P) ≤ (beginAt b P w:ℝ) := Nat.le_ceil _
  have hu : (beginAt b P w:ℝ) < b*(w.lo-P)+1 := Nat.ceil_lt_add_one h1
  have hr : (endAt b P w:ℝ) ≤ b*(w.hi-P) := Nat.floor_le h2
  have hv : b*(w.hi-P) < (endAt b P w:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 := mul_le_mul_of_nonneg_left (wide w0) hp
  have h4 := mul_le_mul_of_nonneg_left w0.wide hp
  have hb' : 4 ≤ (b:ℝ) := by exact_mod_cast hb
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp ?_,Nat.cast_le (α:=ℝ) |>.mp ?_,?_,?_,?_⟩
  · linarith only [hu,hv,h3,hb']
  · linarith only [hr,mul_le_mul_of_nonneg_left w0.right hp]
  · unfold origin
    linarith only [hl]
  · unfold origin
    linarith only [hr]
  linarith only [hu,hv,h4]

theorem bounds (tr : Trim q B b P u v w) (hi : i ∈ Ico u v) :
    b*w.lo ≤ origin P b i ∧ origin P b i+1 ≤ b*w.hi := by
  have hl : (u:ℝ) ≤ i := Nat.cast_le.mpr (mem_Ico.mp hi).1
  have hu : (i:ℝ)+1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt (mem_Ico.mp hi).2
  have h1 := tr.left
  have h2 := tr.right
  unfold origin at *
  exact ⟨by linarith only [hl,h1],by linarith only [hu,h2]⟩

end Lumen.LongPortions
end
