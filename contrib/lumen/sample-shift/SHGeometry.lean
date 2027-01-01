import SHEnds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

theorem advance (ht : t ∈ Set.Icc (0:ℝ) (3/4)) (hs : s ∈ Set.Icc (0:ℝ) (1/4))
    (hr : 0 < R) (he : R*s ≤ ε) :
    |(curve R (t+s)).1-(curve R t).1| ≤ 4*ε ∧
    |(curve R (t+s)).2-(curve R t).2| ≤ 4*ε := by
  have ht' := ht.1
  have hs' := hs.1
  have hu : t+s ≤ 1 := by linarith [ht.2,hs.2]
  have hw : t ≤ 1 := by linarith
  have hb : (t+s)^2+(t+s)*t+t^2 ≤ 4 := by
    nlinarith only [mul_le_mul hu hu (add_nonneg ht' hs') zero_le_one,
      mul_le_mul hw hw ht' zero_le_one,mul_le_mul hu hw ht' zero_le_one]
  have hh : 2*t+s ≤ 4 := by linarith
  simp only [curve]
  rw [show R*(t+s)^2-R*t^2 = R*s*(2*t+s) by ring,
    show R*(t+s)^3-R*t^3 = R*s*((t+s)^2+(t+s)*t+t^2) by ring,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left hh (mul_nonneg hr.le hs')]
  · linarith only [he,mul_le_mul_of_nonneg_left hb (mul_nonneg hr.le hs')]

theorem taylor (ht : t ∈ Set.Icc (0:ℝ) (3/4)) (hs : s ∈ Set.Icc (0:ℝ) (1/4))
    (hr : 0 < R) (h : ℕ) (he : h*(R/N) = R*s) :
    let y := curve R t + move (R/N) t h
    |(curve R (t+s)).1-y.1| + |(curve R (t+s)).2-y.2| ≤ 5*R*s^2 := by
  have ht' := ht.1
  have hs' := hs.1
  have hh : 3*t+s ≤ 4 := by linarith [ht.2,hs.2]
  simp only [curve,move,Prod.fst_add,Prod.snd_add,he]
  rw [show R*(t+s)^2-(R*t^2+R*s*(2*t)) = R*s^2 by ring,
    show R*(t+s)^3-(R*t^3+R*s*(3*t^2)) = R*s^2*(3*t+s) by ring,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ R*s^2)]

theorem poly_move (D : ℕ) (a : ℤ × ℤ → ℂ) (z v : ℝ × ℝ) :
    poly D a (torus z + v) = poly D a (z + v) := by
  refine sum_congr rfl fun k _ => congrArg (fun x => a k*x) ?_
  have hp := periodic k (z+v) (-⌊z.1⌋) (-⌊z.2⌋)
  rw [← hp]
  congr 1
  ext <;> simp only [torus,Int.fract,Int.cast_neg,Prod.fst_add,Prod.snd_add] <;> ring

end Lumen.Shift
end
