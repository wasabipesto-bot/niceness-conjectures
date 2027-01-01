import SSBounds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}

def nodesIn (D : ℕ) (l ρ : ℝ) :=
  (range D).filter (fun j : ℕ => (j:ℝ)/D < l+2*ρ)

def test (a l y : ℝ) : ℝ := if Int.fract (y-a) < l then 1 else 0

theorem complement_le (hl : 0 ≤ l) (a y : ℝ) :
    1-test a l y ≤ test (a+l) (1-l) y := by
  unfold test
  split_ifs with h h' h' <;> norm_num
  have he : Int.fract (y-(a+l)) = Int.fract (y-a)-l := by
    rw [← Int.fract_sub_intCast _ ⌊y-a⌋,show y-(a+l)-(⌊y-a⌋:ℝ) = Int.fract (y-a)-l by
      rw [Int.fract]; ring]
    exact Int.fract_eq_self.mpr ⟨sub_nonneg.mpr (le_of_not_gt h),
      by linarith only [Int.fract_lt_one (y-a),hl]⟩
  rw [he] at h'
  linarith only [h',Int.fract_lt_one (y-a)]

theorem few_nodes (hd : 0 < D) (hl : 0 ≤ l) (hr : 0 < ρ) :
    (#(nodesIn D l ρ):ℝ) ≤ (l+2*ρ)*D+1 := by
  have hs : nodesIn D l ρ ⊆ range ⌈(l+2*ρ)*D⌉₊ := by
    intro j hj
    exact mem_range.mpr (Nat.lt_ceil.mpr ((div_lt_iff₀ (by positivity : (0:ℝ) < D)).mp
      (mem_filter.mp hj).2))
  have hc := card_le_card hs
  rw [card_range] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.ceil_lt_add_one (by positivity)).le

theorem missed (hd : 0 < D) (hj : j ∈ range D) (hv : Int.fract y < l)
    (ht : ¬ (j:ℝ)/D < l+2*ρ) : Far ρ (y+ρ-j/(D:ℝ)) := by
  intro z
  have hu : (j:ℝ)/D < 1 := (div_lt_one (by positivity)).mpr
    (by exact_mod_cast mem_range.mp hj)
  have hv' := Int.fract_nonneg y
  rw [Int.fract] at hv hv'
  rcases le_or_gt ⌊y⌋ z with hz|hz
  · have hz' : (⌊y⌋:ℝ) ≤ z := by exact_mod_cast hz
    exact le_trans (by linarith only [hz',hv,ht]) (neg_le_abs _)
  have hz' : (z:ℝ)+1 ≤ ⌊y⌋ := by exact_mod_cast (show z+1 ≤ ⌊y⌋ by omega)
  exact le_trans (by linarith only [hz',hu,hv']) (le_abs_self _)

end Lumen.PhaseIntervals
end
