import PIRecord

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}
open Lumen.WeightedParents
variable {q A B η : ℝ} {b n P T u v : ℕ}

/-- The two endpoint values may be set independently when the endpoints differ. -/
structure Arc (a l : ℝ) (f : ℝ → ℝ) : Prop where
  bounds : ∀ y, 0 ≤ f y ∧ f y ≤ 1
  outside : ∀ y, l < Int.fract (y-a) → f y = 0
  inside : ∀ y, 0 < Int.fract (y-a) → Int.fract (y-a) < l → f y = 1

theorem opposite {f : ℝ → ℝ} (hf : Arc a l f) (hl : l ≤ 1) (y : ℝ)
    (hy : 1-l < Int.fract (y-(a+l))) : 1-f y = 0 := by
  have hz := Int.fract_lt_one (y-(a+l))
  let z := ⌊y-(a+l)⌋ + 1
  have he : Int.fract (y-a) = Int.fract (y-(a+l)) + l - 1 := by
    have e : y-a-(z:ℝ) = Int.fract (y-(a+l)) + l - 1 := by
      rw [Int.fract]
      unfold z
      push_cast
      ring
    rw [← Int.fract_sub_intCast _ z,e]
    exact Int.fract_eq_self.mpr ⟨by linarith only [hy],by linarith only [hz,hl]⟩
  rw [hf.inside y (by linarith only [he,hy]) (by linarith only [he,hz]),sub_self]

def controls (S : Finset ℕ) (w x : ℕ → ℝ) (C : ℝ) :=
  ∀ a l : ℝ, 0 ≤ l → l ≤ 1 → |hits S w x a l - l*(∑ i ∈ S, w i)| ≤ C

theorem closed_upper {C : ℝ} {f : ℝ → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : controls S w x C) (hl : 0 ≤ l)
    (hf : ∀ y, f y ≤ 1) (ho : ∀ y, l < Int.fract (y-a) → f y = 0) :
    (∑ i ∈ S, w i * f (x i)) - l*(∑ i ∈ S, w i) ≤ C := by
  let M := ∑ i ∈ S, w i
  have hm : 0 ≤ M := sum_nonneg hw
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε/(M+1)
  have hp : 0 < δ := by unfold δ; positivity
  have hδ : δ*M ≤ ε := by
    have he : δ*(M+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hp,he]
  let t := min (l+δ) 1
  have ht : (∑ i ∈ S, w i * f (x i)) ≤ hits S w x a t := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [test]
    split_ifs with hh
    · exact hf _
    have hu : l < Int.fract (x i-a) := by
      by_contra! he
      exact hh (lt_min (by linarith only [he,hp]) (Int.fract_lt_one _))
    exact (ho _ hu).le
  have he : hits S w x a t - t*M ≤ C :=
    (abs_le.mp (h a t (le_min (by positivity) zero_le_one) (min_le_right _ _))).2
  have hv : t*M ≤ (l+δ)*M := mul_le_mul_of_nonneg_right (min_le_left _ _) hm
  change (∑ i ∈ S, w i * f (x i)) - l*M ≤ C+ε
  linarith only [he,ht,hδ,hv]

end Lumen.PhaseIntervals
end
