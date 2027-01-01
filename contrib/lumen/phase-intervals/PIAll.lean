import PIEndpoints

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}
open Lumen.WeightedParents
variable {q A B η : ℝ} {b n P T u v : ℕ}

theorem brackets {C : ℝ} {f : ℝ → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : controls S w x C) (hl : 0 ≤ l) (hl' : l ≤ 1) (hf : Arc a l f) :
    |(∑ i ∈ S, w i * f (x i)) - l*(∑ i ∈ S, w i)| ≤ C := by
  refine abs_le.mpr ⟨?_,closed_upper hw h hl (fun y => (hf.bounds y).2) hf.outside⟩
  have he := closed_upper (f:=fun y => 1-f y) hw h (sub_nonneg.mpr hl')
    (fun y => sub_le_self _ (hf.bounds y).1) (opposite hf hl')
  simp only [mul_sub,mul_one,sum_sub_distrib] at he
  linarith only [he]

/-- The exceptional set also works for all endpoint conventions. -/
theorem all_arcs (g : Grid q A B n b w) (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    ∃ E ⊆ range n, 4*(T:ℝ)^2 * (#E:ℝ) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ u v : ℕ, u ≤ v → v ≤ b →
        ∀ a l : ℝ, 0 ≤ l → l ≤ 1 → ∀ f : ℝ → ℝ, Arc a l f →
          |(∑ r ∈ Ico u v, w r * f (value q A B b j r)) - l*(∑ r ∈ Ico u v, w r)| ≤
            12*b/(T:ℝ) := by
  obtain ⟨E,hs,hc,he⟩ := intervals g ht hb
  refine ⟨E,hs,hc,?_⟩
  intro j hj hE u v hu hv a l hl hl' f hf
  exact brackets (fun r _ => (g.mask r).1) (he j hj hE u v hu hv) hl hl' hf

end Lumen.PhaseIntervals
end
