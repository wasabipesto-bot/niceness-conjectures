import GRRecord
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

theorem upper (hn : 0 < N) (hac : a ≤ c)
    (h : ∀ i ∈ J, sample ξ N i ∈ Set.Icc a c) : (#J:ℝ) ≤ N*(c-a)+1 := by
  have hs : J ⊆ Finset.Icc ⌈N*a-ξ⌉ ⌊N*c-ξ⌋ := by
    intro i hi
    obtain ⟨hl,hu⟩ := h i hi
    rw [sample,le_div_iff₀ hn] at hl
    rw [sample,div_le_iff₀ hn] at hu
    rw [mem_Icc,Int.ceil_le,Int.le_floor]
    constructor <;> linarith
  have he := card_le_card hs
  rw [Int.card_Icc] at he
  by_cases hh : 0 ≤ ⌊N*c-ξ⌋ + 1 - ⌈N*a-ξ⌉
  · have hh' : (#J:ℤ) ≤ ⌊N*c-ξ⌋+1-⌈N*a-ξ⌉ := by omega
    have hr := Int.cast_le (R:=ℝ) |>.mpr hh'
    push_cast at hr
    linarith only [hr,Int.le_ceil (N*a-ξ),Int.floor_le (N*c-ξ)]
  · rw [show #J = 0 by omega,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hn.le (sub_nonneg.mpr hac)) zero_le_one

theorem lower (hn : 0 < N)
    (h : ∀ i, sample ξ N i ∈ Set.Ioo a c → i ∈ J) : N*(c-a)-1 ≤ (#J:ℝ) := by
  have hs : Finset.Ioo ⌊N*a-ξ⌋ ⌈N*c-ξ⌉ ⊆ J := by
    intro i hi
    rw [mem_Ioo,Int.floor_lt,Int.lt_ceil] at hi
    apply h
    rw [Set.mem_Ioo,sample,lt_div_iff₀ hn,div_lt_iff₀ hn]
    constructor <;> linarith
  have he := card_le_card hs
  rw [Int.card_Ioo] at he
  have hh : ⌈N*c-ξ⌉-⌊N*a-ξ⌋-1 ≤ (#J:ℤ) := by omega
  have hr := Int.cast_le (R:=ℝ) |>.mpr hh
  push_cast at hr
  linarith only [hr,Int.le_ceil (N*c-ξ),Int.floor_le (N*a-ξ)]

end Lumen.GridStart
end
