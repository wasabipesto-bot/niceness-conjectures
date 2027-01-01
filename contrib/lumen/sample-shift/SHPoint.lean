import SHPrefix

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Shift
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Strips Lumen.Translate Lumen.Sampled
open scoped BigOperators Classical
variable {D H b i d : ℕ} {R N ξ ε t s c γ : ℝ} {j : ℤ} {a : ℤ × ℤ → ℂ}
variable {U : ℤ × ℤ → ℂ}

def cost (D H : ℕ) (R N : ℝ) := 40*π*D*R*(H/N)^2

theorem pointwise (ht : t ∈ Set.Icc (0:ℝ) (3/4))
    (hr : 0 < R) (hn : 0 < N) (hw : (H:ℝ)/N ≤ 1/4) (he : R*(H/N) ≤ ε)
    (hf : Small (poly D a)) (hl : Regular D (poly D a)) (U : ℤ × ℤ → ℂ)
    (h : ℕ) (hh : h ∈ range H) :
    ‖original R U (poly D a) (t+h/N) - linear R N U (poly D a) h t‖ ≤
      cost D H R N + (if risk R ε t then 4 else 0) := by
  have hs : (h:ℝ)/N ≤ H/N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hh).le) hn.le
  have hw' : (h:ℝ)/N ∈ Set.Icc (0:ℝ) (1/4) := ⟨by positivity,hs.trans hw⟩
  split
  · have hu : ‖linear R N U (poly D a) h t‖ ≤ 2 := by
      rw [linear,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cap_unit _ _)).trans (hf _)
    refine (norm_sub_le _ _).trans ((add_le_add (control hf _ _ _) hu).trans ?_)
    unfold cost
    linarith only [show 0 ≤ 40*π*D*R*((H:ℝ)/N)^2 by positivity]
  · rename_i hx
    have hk := keep ht hw' hr ((mul_le_mul_of_nonneg_left hs hr.le).trans he) hx
    rw [add_zero,original,linear,hk,← mul_sub,norm_mul,poly_torus,poly_move]
    refine (mul_le_of_le_one_left (norm_nonneg _) (cap_unit _ _)).trans ((hl _ _).trans ?_)
    have htay := taylor ht hw' hr h (show h*(R/N) = R*(h/N) by ring)
    calc
      _ ≤ 8*π*D*(5*R*(h/N)^2) := mul_le_mul_of_nonneg_left htay (by positivity)
      _ ≤ 8*π*D*(5*R*(H/N)^2) := by gcongr
      _ = _ := by unfold cost; ring

theorem at_index (hj : j ∈ W N ξ)
    (hr : 0 < R) (hn : 0 < N) (hw : (H:ℝ)/N ≤ 1/4) (he : R*(H/N) ≤ ε)
    (hf : Small (poly D a)) (hl : Regular D (poly D a)) (U : ℤ × ℤ → ℂ)
    (h : ℕ) (hh : h ∈ range H) :
    ‖original R U (poly D a) (sample ξ N (j+h)) -
      linear R N U (poly D a) h (sample ξ N j)‖ ≤ cost D H R N +
        (if closeTo 1 (4*ε) (points R N ξ j).1 ∨ closeTo 1 (4*ε) (points R N ξ j).2
          then 4 else 0) := by
  obtain ⟨h1,h2⟩ := (mem_window hn).mp hj
  rw [show sample ξ N (j+h) = sample ξ N j + h/N by unfold sample; push_cast; ring]
  have hhx := pointwise (t:=sample ξ N j) ⟨by linarith,by linarith⟩ hr hn hw he hf hl U h hh
  split at hhx
  · rename_i hh0
    rwa [ite_eq_left (show closeTo 1 (4*ε) (points R N ξ j).1 ∨ closeTo 1 (4*ε) (points R N ξ j).2 from hh0)]
  · rename_i hh0
    rwa [ite_eq_right (show ¬ (closeTo 1 (4*ε) (points R N ξ j).1 ∨ closeTo 1 (4*ε) (points R N ξ j).2) from hh0)]

end Lumen.Shift
end
