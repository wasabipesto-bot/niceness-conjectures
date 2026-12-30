import PTWeights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PolyTest
open Finset Real Lumen.NearVertex Lumen.Intervals
open Lumen.ShellEnergy Lumen.DyadicEnergy Lumen.Saving
open Lumen.KL (wave wave_add wave_int unit_wave phase)
open scoped BigOperators Classical ComplexConjugate
variable {q L M i b d : ℕ} {R N w ξ c γ : ℝ} {p k : ℤ × ℤ}

variable {A : ℕ → ℤ × ℤ → ℂ}

def cell (w t : ℝ) := ⌊(t-1/2)/w⌋₊

def torus (z : ℝ × ℝ) : ℝ × ℝ := (Int.fract z.1,Int.fract z.2)

def observed (R N ξ w : ℝ) (F : ℕ → ℝ × ℝ → ℂ) :=
  (∑ j ∈ window ξ N (1/2) (1/4),
    F (cell w (sample ξ N j)) (torus (curve R (sample ξ N j)))) /
      (#(window ξ N (1/2) (1/4)):ℂ)

theorem poly_torus (a : ℤ × ℤ → ℂ) (z : ℝ × ℝ) (L : ℕ) :
    poly L a (torus z) = poly L a z := by
  refine sum_congr rfl fun p _ => congrArg (fun t => a p*t) ?_
  simpa only [torus,Int.fract,Int.cast_neg,sub_eq_add_neg] using
    periodic p z (-⌊z.1⌋) (-⌊z.2⌋)

theorem cell_eq {j : ℤ} (hn : 0 < N) (hw : 0 < w)
    (hj : j ∈ window ξ N (start w i) w) : cell w (sample ξ N j) = i := by
  obtain ⟨hl,hu⟩ := (mem_window hn).mp hj
  unfold start at hl hu
  have hp : 0 ≤ sample ξ N j - 1/2 := by
    linarith only [hl,show 0 ≤ (i:ℝ)*w by positivity]
  rw [cell,Nat.floor_eq_iff (div_nonneg hp hw.le),le_div_iff₀ hw,div_lt_iff₀ hw]
  constructor <;> linarith only [hl,hu]

theorem collect (g : Grid M R N w) (ξ : ℝ) (F : ℕ → ℝ × ℝ → ℂ)
    (hf : ∀ i ∈ range M, ∀ z, F i (torus z) = F i z) :
    (∑ j ∈ window ξ N (1/2) (1/4),
      F (cell w (sample ξ N j)) (torus (curve R (sample ξ N j)))) =
    ∑ i ∈ range M, ∑ j ∈ window ξ N (start w i) w, F i (curve R (sample ξ N j)) := by
  rw [← Intervals.cover g.hn g.hw g.hm ξ,sum_biUnion (Intervals.disjoint g.hn g.hw M ξ)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [cell_eq g.hn g.hw hj,hf i hi]

theorem regroup (g : Grid M R N w) (ξ : ℝ) (F : ℕ → ℝ × ℝ → ℂ)
    (hf : ∀ i ∈ range M, ∀ z, F i (torus z) = F i z) :
    observed R N ξ w F = grouped M R N ξ w F := by
  rw [observed,collect g ξ F hf,div_eq_mul_inv,sum_mul,grouped,target]
  refine sum_congr rfl fun i _ => ?_
  have hp : (#(window ξ N (start w i) w):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (window_pos g ξ _).ne'
  rw [weight,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,localMean]
  field_simp

/-- The limit of the equal-square Riemann sums. We prove convergence on every
test in the family before using the limit. -/
def torusMean (f : ℝ × ℝ → ℂ) :=
  Filter.limUnder Filter.atTop (fun q : ℕ => quadrature q f)

theorem mean_poly (L : ℕ) (a : ℤ × ℤ → ℂ) : torusMean (poly L a) = a (0,0) :=
  (mean_limit L a).limUnder_eq

theorem discrepancy (g : Grid M R N w) (hA : Bounded M L A) (ξ : ℝ) :
    ‖observed R N ξ w (fun i => poly L (A i)) -
      target M N ξ w (fun i => torusMean (poly L (A i)))‖^2 ≤
      mass M R N ξ w (frequencies L) := by
  simp_rw [mean_poly]
  rw [regroup g ξ _ (fun _ _ z => poly_torus _ z _)]
  exact grouped_square g hA ξ

end Lumen.PolyTest
end
