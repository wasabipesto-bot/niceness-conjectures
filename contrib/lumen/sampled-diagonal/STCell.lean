import STLocal

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Sampled
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ} {F : ℝ × ℝ → ℂ}

def empirical (N ξ : ℝ) (f : ℝ → ℂ) :=
  (∑ j ∈ window ξ N (1/2) (1/4), f (sample ξ N j)) / (#(window ξ N (1/2) (1/4)):ℂ)

def tag (w t : ℝ) := start w (cell w t)

theorem tagged (g : Grid M R N w) {j : ℤ} (hj : j ∈ window ξ N (1/2) (1/4)) :
    let t := sample ξ N j
    t ∈ Set.Icc (0:ℝ) 1 ∧ tag w t ∈ Set.Icc (0:ℝ) 1 ∧ |t-tag w t| ≤ w := by
  have ⟨ht,hu⟩ := (mem_window g.hn).mp hj
  rw [← Intervals.cover g.hn g.hw g.hm ξ] at hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  have ⟨h1,h2⟩ := (mem_window g.hn).mp hi
  dsimp only [tag]
  rw [cell_eq g.hn g.hw hi]
  have hn : 0 ≤ start w i := add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg i) g.hw.le)
  refine ⟨⟨by linarith,by linarith⟩,⟨hn,by linarith⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

theorem constant_mean (g : Grid M R N w) (ξ : ℝ) (i : ℕ) (z : ℂ) :
    localMean R N ξ w i (fun _ => z) = z := by
  have hp := Nat.cast_ne_zero (R:=ℂ) |>.mpr (window_pos g ξ (start w i)).ne'
  rw [localMean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp]

theorem target_tags (g : Grid M R N w) (ξ : ℝ) (v : ℝ → ℂ) :
    target M N ξ w (fun i => v (start w i)) = empirical N ξ (fun t => v (tag w t)) := by
  have h := regroup g ξ (fun i _ => v (start w i)) (fun _ _ _ => rfl)
  unfold grouped at h
  simp_rw [constant_mean g] at h
  exact h.symm

theorem compare_tags (g : Grid M R N w) (ξ : ℝ) (v : ℝ → ℝ → ℂ) {B : ℝ}
    (hb : 0 ≤ B) (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      |t-u| ≤ w → ‖v t t - v t u‖ ≤ B) :
    ‖empirical N ξ (fun t => v t t) - empirical N ξ (fun t => v t (tag w t))‖ ≤ B := by
  refine avg_change _ _ _ hb fun j hj => ?_
  obtain ⟨ht,hu,hw⟩ := tagged g hj
  exact hv _ ht _ hu hw

end Lumen.Sampled
end
