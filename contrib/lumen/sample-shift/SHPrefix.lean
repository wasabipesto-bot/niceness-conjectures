import SHGeometry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

def digits (R t : ℝ) : ℤ × ℤ := (⌊(curve R t).1⌋,⌊(curve R t).2⌋)

def bounded (R N ξ : ℝ) (U : ℤ × ℤ → ℂ) :=
  ∀ j ∈ W N ξ, ‖U (digits R (sample ξ N j))‖ ≤ 1

def cap (U : ℤ × ℤ → ℂ) (k : ℤ × ℤ) := if ‖U k‖ ≤ 1 then U k else 0

theorem cap_unit (U : ℤ × ℤ → ℂ) (k : ℤ × ℤ) : ‖cap U k‖ ≤ 1 := by
  unfold cap
  split
  · assumption
  · simp

theorem stable {x y δ : ℝ} (h : ¬closeTo 1 δ (Int.fract x)) (hm : |y-x| ≤ δ) :
    ⌊y⌋ = ⌊x⌋ := by
  have aux (a : ℤ) : δ < |Int.fract x - (a:ℝ)| := by
    by_contra! hh
    exact h ⟨a,by simpa using hh⟩
  have h0 := aux 0
  have h1 := aux 1
  rw [Int.cast_zero,sub_zero,abs_of_nonneg (Int.fract_nonneg _)] at h0
  rw [Int.cast_one,abs_of_neg (sub_neg.mpr (Int.fract_lt_one _))] at h1
  rw [Int.floor_eq_iff]
  constructor <;> linarith only [h0,h1,Int.fract_add_floor x,(abs_le.mp hm).1,(abs_le.mp hm).2]

def risk (R ε t : ℝ) := closeTo 1 (4*ε) (Int.fract (curve R t).1) ∨
  closeTo 1 (4*ε) (Int.fract (curve R t).2)

theorem keep (ht : t ∈ Set.Icc (0:ℝ) (3/4)) (hs : s ∈ Set.Icc (0:ℝ) (1/4))
    (hr : 0 < R) (he : R*s ≤ ε) (h : ¬risk R ε t) :
    digits R (t+s) = digits R t := by
  have hh := advance ht hs hr he
  exact Prod.ext (stable (not_or.mp h).1 hh.1) (stable (not_or.mp h).2 hh.2)

def original (R : ℝ) (U : ℤ × ℤ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) :=
  cap U (digits R t) * F (torus (curve R t))

def linear (R N : ℝ) (U : ℤ × ℤ → ℂ) (F : ℝ × ℝ → ℂ) (h : ℕ) (t : ℝ) :=
  cap U (digits R t) * F (torus (curve R t) + move (R/N) t h)

theorem control (hf : Small (poly D a)) (U : ℤ × ℤ → ℂ) (R t : ℝ) :
    ‖original R U (poly D a) t‖ ≤ 2 := by
  rw [original,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cap_unit _ _)).trans (hf _)

end Lumen.Shift
end
