import CSSlice

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.CleanStep
open Finset Real Lumen.Bins Lumen.PolyTest Lumen.DigitCenter Lumen.Saving
open Lumen.Sampled Lumen.Parent Lumen.NearVertex
open scoped BigOperators Classical
variable {b n l i m r d : ℕ} {N ξ γ c : ℝ} {S Z : Finset ℕ}

def headPair (k : ℤ × ℤ) : Idx := (k.1.toNat,k.2.toNat)

def full (b i : ℕ) (t : ℝ) := address (b^i) (t^2,t^3)

theorem position (b m r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ⌊((b^(r+m):ℕ):ℝ)*x⌋.toNat =
      ⌊((b^m:ℕ):ℝ)*Int.fract ((b:ℝ)^r*x)⌋.toNat + b^m*⌊(b:ℝ)^r*x⌋.toNat := by
  let y := (b:ℝ)^r*x
  have he : ((b^(r+m):ℕ):ℝ)*x =
      ((b^m:ℕ):ℝ)*Int.fract y + (((b^m:ℕ):ℤ)*⌊y⌋:ℤ) := by
    unfold y
    rw [Int.fract]
    push_cast
    rw [pow_add]
    ring
  have hy : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr (by unfold y; positivity)
  rw [he,Int.floor_add_intCast,Int.toNat_add
    (Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _))) (by positivity),
    Int.toNat_mul (by positivity) hy,Int.toNat_natCast]

theorem sliced (b r m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    full b (r+m) t =
      combine (b^m) (headPair (Shift.digits ((b:ℝ)^r) t))
        (address (b^m) (torus (curve ((b:ℝ)^r) t))) := by
  exact Prod.ext (position b m r (sq_nonneg t)) (position b m r (pow_nonneg ht 3))

end Lumen.CleanStep
end
