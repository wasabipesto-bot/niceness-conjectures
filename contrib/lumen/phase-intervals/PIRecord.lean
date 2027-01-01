import PIException

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}
open Lumen.WeightedParents
variable {q A B η : ℝ} {b n P T u v : ℕ}

variable (g : Grid q A B n b w)
include g

/-- One exceptional set for all digit blocks and circular arcs at a fixed mask. -/
theorem uniform (hd : 0 < D) (hp : 32*D ≤ P) (hb : P^5 ≤ b)
    (hr : 0 < ρ) (hη : 0 < η) :
    ∃ E ⊆ range n, (P:ℝ)^2 * (#E:ℝ) * η^2 ≤ 256*D^2*B ∧
      ∀ j ∈ range n, j ∉ E → ∀ u v : ℕ, u ≤ v → v ≤ b →
        ∀ a l : ℝ, 0 ≤ l → l ≤ 1 →
          |hits (Ico u v) w (value q A B b j) a l - l*(∑ r ∈ Ico u v, w r)| ≤
            (loss D ρ + η)*b := by
  refine ⟨bad D η q A B n b w,filter_subset _ _,few_bad g hp hb hη,?_⟩
  intro j hj he u v hu hv a l hl hl'
  have hj' : total D q A B b w j ≤ η*b :=
    le_of_not_ge (fun h => he (mem_filter.mpr ⟨hj,h⟩))
  exact good g hd hr hj' hu hv a hl hl'

/-- A finite form of the weighted conclusion in C4.38 §2.3 for parent indices. -/
theorem intervals (ht : 0 < T) (hb : (32*T^4)^5 ≤ b) :
    ∃ E ⊆ range n, 4*(T:ℝ)^2 * (#E:ℝ) ≤ B ∧
      ∀ j ∈ range n, j ∉ E → ∀ u v : ℕ, u ≤ v → v ≤ b →
        ∀ a l : ℝ, 0 ≤ l → l ≤ 1 →
          |hits (Ico u v) w (value q A B b j) a l - l*(∑ r ∈ Ico u v, w r)| ≤
            12*b/(T:ℝ) := by
  have hp : 32*T^2 ≤ 32*T^4 := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))
  have hr : 0 < 1/(T:ℝ) := by positivity
  obtain ⟨E,hE,he,hj⟩ := uniform g (pow_pos ht 2) hp hb hr hr
  refine ⟨E,hE,?_,?_⟩
  · push_cast at he
    have e : (32*(T:ℝ)^4)^2 * (#E:ℝ) * (1/T)^2 =
        256*((T:ℝ)^2)^2 * (4*(T:ℝ)^2 * (#E:ℝ)) := by
      field_simp
      ring
    rw [e] at he
    exact le_of_mul_le_mul_left he (by positivity)
  intro j hj' hne u v hu hv a l hl hl'
  refine (hj j hj' hne u v hu hv a l hl hl').trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add (loss_scale ht)
    (le_refl (1/(T:ℝ)))) (Nat.cast_nonneg b)).trans_eq ?_
  ring

end Lumen.PhaseIntervals
end
