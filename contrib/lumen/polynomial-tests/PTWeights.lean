import PTLocal

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PolyTest
open Finset Real Lumen.NearVertex Lumen.Intervals
open Lumen.ShellEnergy Lumen.DyadicEnergy Lumen.Saving
open Lumen.KL (wave wave_add wave_int unit_wave phase)
open scoped BigOperators Classical ComplexConjugate
variable {q L M i b d : ℕ} {R N w ξ c γ : ℝ} {p k : ℤ × ℤ}

variable {A : ℕ → ℤ × ℤ → ℂ}

theorem weighted_cs {α : Type*} (s : Finset α) (r : α → ℝ) (z : α → ℂ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i ∈ s, r i = 1) :
    ‖∑ i ∈ s, (r i:ℂ)*z i‖^2 ≤ ∑ i ∈ s, r i * ‖z i‖^2 := by
  have h := norm_sum_le s (fun i => (r i:ℂ)*z i)
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr _)] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have e (i : α) : √(r i) * (√(r i) * ‖z i‖) = r i * ‖z i‖ := by
    rw [← mul_assoc,Real.mul_self_sqrt (hr i)]
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => √(r i)) (fun i => √(r i) * ‖z i‖)
  simp_rw [e,mul_pow,Real.sq_sqrt (hr _),hs,one_mul] at hc
  exact hc

def target (M : ℕ) (N ξ w : ℝ) (u : ℕ → ℂ) :=
  ∑ i ∈ range M, (weight ξ N w i:ℂ)*u i

def grouped (M : ℕ) (R N ξ w : ℝ) (F : ℕ → ℝ × ℝ → ℂ) :=
  target M N ξ w fun i => localMean R N ξ w i (F i)

def Bounded (M L : ℕ) (A : ℕ → ℤ × ℤ → ℂ) :=
  ∀ i ∈ range M, ∀ z, ‖poly L (A i) z‖ ≤ 1

theorem grouped_square (g : Grid M R N w) (hA : Bounded M L A) (ξ : ℝ) :
    ‖grouped M R N ξ w (fun i => poly L (A i)) -
      target M N ξ w (fun i => A i (0,0))‖^2 ≤
      mass M R N ξ w (frequencies L) := by
  unfold grouped target mass
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (weighted_cs (range M) (weight ξ N w)
    (fun i => localMean R N ξ w i (poly L (A i)) - A i (0,0)) (weight_nonneg _ _ _)
    (weight_sum g.hn g.hw g.hm g.hnw ξ)).trans ?_
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (local_square g (hA i hi) ξ i) (weight_nonneg _ _ _ _)

end Lumen.PolyTest
end
