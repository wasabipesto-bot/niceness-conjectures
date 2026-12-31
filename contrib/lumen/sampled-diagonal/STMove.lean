import TSFrozen

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Sampled
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ} {F : ℝ × ℝ → ℂ}

def Regular (D : ℕ) (F : ℝ × ℝ → ℂ) :=
  ∀ z v, ‖F z - F v‖ ≤ 8*π*D*(|z.1-v.1|+|z.2-v.2|)

def cost (D H : ℕ) (β w : ℝ) := 256*π*D*H*|β| *w

theorem motion (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : |t-u| ≤ w) (β : ℝ) {h : ℕ} (hh : h ∈ range H) (z : ℝ × ℝ) :
    |(z+move β t h).1-(z+move β u h).1| + |(z+move β t h).2-(z+move β u h).2| ≤
      8*H*|β| *w := by
  have hx : |t+u| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  have hn : (h:ℝ) ≤ H := Nat.cast_le.mpr (mem_range.mp hh).le
  have hp := (abs_nonneg _).trans hw
  simp only [move,Prod.fst_add,Prod.snd_add,add_sub_add_left_eq_sub]
  rw [show h*β*(2*t)-h*β*(2*u) = 2*h*β*(t-u) by ring,
    show h*β*(3*t^2)-h*β*(3*u^2) = 3*h*β*(t+u)*(t-u) by ring]
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg h : 0 ≤ (h:ℝ)),
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by norm_num : (0:ℝ) < 3)]
  calc
    _ ≤ 2*H*|β| *w + 3*H*|β| *2*w := by gcongr
    _ = _ := by ring

theorem shift_diff (hH : 0 < H) (hf : Regular D F)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : |t-u| ≤ w) (β : ℝ) (z : ℝ × ℝ) :
    ‖meanShift H β F t z - meanShift H β F u z‖ ≤ 64*π*D*H*|β| *w := by
  rw [meanShift,meanShift,← sub_div,← sum_sub_distrib]
  refine mean_bound hH fun h hh => ?_
  exact (hf _ _).trans ((mul_le_mul_of_nonneg_left (motion ht hu hw β hh z)
    (by positivity)).trans_eq (by ring))

end Lumen.Sampled
end
