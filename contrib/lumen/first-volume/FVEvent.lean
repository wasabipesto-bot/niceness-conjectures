import FVLength
import GDStart

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FirstVolume
open Real Finset Lumen.FirstClean Lumen.FirstMass Lumen.CurvedUnits
open scoped Classical
variable {b : ℕ} {e f : ℕ ⊕ ℕ} {Z D : Finset ℕ} {B x y t : ℝ}

open Lumen.Endpoint Lumen.UniformTransfer

theorem at_zero (b : ℕ) (hx : 0 ≤ x) (hu : x < 1) :
    letter b 0 x = (⌊(b:ℝ)*x⌋₊:ℤ) := by
  rw [letter,pow_zero,one_mul,Int.floor_eq_zero_iff.mpr ⟨hx,hu⟩,mul_zero,sub_zero,
    Nat.zero_add,pow_one,Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) hx)]

theorem event_one (ht : t ∈ Lumen.GridStart.band)
    (hne : ⌊(b:ℝ)*t^3⌋₊ < ⌊(b:ℝ)*t^2⌋₊)
    (hs : ⌊(b:ℝ)*t^2⌋₊ ∈ Z) (hc : ⌊(b:ℝ)*t^3⌋₊ ∈ Z) :
    event b 1 Z t := by
  obtain ⟨hn,hu⟩ := Lumen.GridStart.in_band ht
  have h0 : written b 1 t 0 = (⌊(b:ℝ)*t^2⌋₊:ℤ) := by
    change letter b 0 (t^2) = _
    exact at_zero b (sq_nonneg t) (pow_lt_one₀ hn hu (by decide))
  have h1 : written b 1 t 1 = (⌊(b:ℝ)*t^3⌋₊:ℤ) := by
    change letter b 0 (t^3) = _
    exact at_zero b (pow_nonneg hn _) (pow_lt_one₀ hn hu (by decide))
  have hd : written b 1 t 1 ≠ written b 1 t 0 := by
    rw [h1,h0]
    exact_mod_cast hne.ne
  have cases2 : ∀ j : Fin (2*1), j = 0 ∨ j = 1 := by decide
  constructor
  · intro i j he
    rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl
    · rfl
    · exact (hd he.symm).elim
    · exact (hd he).elim
    · rfl
  intro j
  rcases cases2 j with rfl|rfl
  · exact ⟨_,hs,h0.symm⟩
  exact ⟨_,hc,h1.symm⟩

def omitted (b : ℕ) (Z : Finset ℕ) := range b \ Z

theorem inside (hb : 10000 ≤ (b:ℝ)) (hi : e ∈ clean b (omitted b Z)) :
    interval b e ⊆ Lumen.GridStart.clean b 1 Z := by
  intro t ht
  obtain ⟨hband,hx,hy⟩ := trace_pair hb (mem_filter.mp hi).1 ht
  obtain ⟨hlt,hu,hs,hc⟩ := allowed hb hi hx hy
  have hu' : ⌊(b:ℝ)*t^2⌋₊ < b := by exact_mod_cast hu
  refine ⟨hband,event_one hband hlt ?_ ?_⟩
  · exact Classical.byContradiction fun h => hs (mem_sdiff.mpr ⟨mem_range.mpr hu',h⟩)
  exact Classical.byContradiction fun h => hc (mem_sdiff.mpr ⟨mem_range.mpr (hlt.trans hu'),h⟩)

end Lumen.FirstVolume
end
