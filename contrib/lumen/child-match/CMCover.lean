import CMTurn

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ChildMatch
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.FirstClean
open Lumen.SlowChildren Lumen.FastChildren
open scoped Classical
variable {p q B x y m a : ℝ} {P Q b i j r u v : ℕ} {D : Finset ℕ}

/-- The complete fast cut lies inside one slow parent. -/
structure Cover (q B : ℝ) (b P Q u v : ℕ) : Prop where
  row : Row q P B b
  size : 10000 ≤ (b:ℝ)*B
  last : v ≤ b
  slopes : Block q P B b u v
  low : ∀ r ∈ Ico u v, (b:ℝ)*Q ≤ height q (b*B) (origin P b r)
  high : ∀ r ∈ Ico u v, height q (b*B) (origin P b r+1) ≤ (b:ℝ)*Q+b

def fast (q B : ℝ) (b P r : ℕ) := portion q (b*B) (origin P b r)
def slow (q B : ℝ) (b P r : ℕ) := rise q (b*B) (fast q B b P r)
def label (q B : ℝ) (b P Q r : ℕ) := digit (slow q B b P r) - b*Q

theorem index_cast (b P r : ℕ) : origin P b r = (↑(b*P+r):ℝ) := by
  rw [origin,Nat.cast_add,Nat.cast_mul]

variable (c : Cover q B b P Q u v)
include c

theorem big : 0 < (b:ℝ)*B := by linarith only [c.size]

theorem cell (hr : r ∈ Ico u v) : Cell q (b*B) (origin P b r) := by
  have h := lt_of_lt_of_le (mem_Ico.mp hr).2 c.last
  have h0 := within c.row (sample_mem c.row h start_mem)
  have h1 := within c.row (sample_mem c.row h end_mem)
  refine ⟨c.row.exponent,big c,?_,?_,c.slopes _ hr⟩
  · linarith only [(le_div_iff₀ (big c)).mp h0.1]
  · exact (div_le_one (big c)).mp h1.2

theorem chosen (hi : i ∈ kept q P B b D u v) :
    Inside q (b*B) (origin P b i) (fast q B b P i) := by
  obtain ⟨hr,_,hl⟩ := mem_filter.mp hi
  exact contained (cell c hr) c.size (index_cast b P i) hl

theorem digit_eq (hi : i ∈ kept q P B b D u v) :
    digit (fast q B b P i) = b*P+i := by
  have h := chosen c hi
  rw [digit,Nat.floor_eq_iff h.fast.nonneg,← index_cast]
  exact ⟨h.left,by linarith only [h.fast.wide,h.right]⟩

theorem in_slow (hi : i ∈ kept q P B b D u v) :
    (b:ℝ)*Q ≤ (slow q B b P i).lo ∧ (slow q B b P i).hi ≤ (b:ℝ)*Q+b := by
  have h := chosen c hi
  have hr := (mem_filter.mp hi).1
  have hp : 0 ≤ origin P b i := by rw [index_cast]; positivity
  have ht : 0 ≤ (fast q B b P i).hi := by linarith only [h.fast.nonneg,h.fast.wide]
  exact ⟨(c.low i hr).trans (height_mono c.row.exponent (big c) hp h.left),
    (height_mono c.row.exponent (big c) ht h.right).trans (c.high i hr)⟩

end Lumen.ChildMatch
end
