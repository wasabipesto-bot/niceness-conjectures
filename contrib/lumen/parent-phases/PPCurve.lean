import KLMean
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentPhases
open Finset Real Lumen.KL
open scoped Classical ComplexConjugate
variable {g u v : ℝ → ℝ} {q σ x y A b B h r s t : ℝ} {n : ℕ}

def domain : Set ℝ := Set.Icc (1/8) 1

structure Curved (g u v : ℝ → ℝ) : Prop where
  first : ∀ x ∈ domain, HasDerivAt g (u x) x
  second : ∀ x ∈ domain, HasDerivAt u (v x) x
  bounds : ∀ x ∈ domain, 1/5 ≤ v x ∧ v x ≤ 16
  decreasing : AntitoneOn v domain

def ord1 (σ q x : ℝ) := σ*q*x^(q-1)
def ord2 (σ q x : ℝ) := σ*q*(q-1)*x^(q-1-1)

theorem pos (hx : x ∈ domain) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

theorem powers (hcase : (σ = 1 ∧ q = 3/2) ∨ (σ = -1 ∧ q = 2/3)) :
    Curved (fun x => σ*x^q) (ord1 σ q) (ord2 σ q) := by
  have hpos : 0 < σ*q*(q-1) := by
    rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  constructor
  · intro x hx
    unfold ord1
    rw [mul_assoc]
    exact (Real.hasDerivAt_rpow_const (Or.inl (pos hx).ne')).const_mul _
  · intro x hx
    unfold ord1 ord2
    rw [mul_assoc (σ*q)]
    exact (Real.hasDerivAt_rpow_const (Or.inl (pos hx).ne')).const_mul _
  · intro x hx
    have hpow (z k : ℝ) (hz : z ≤ 0) (hk : -k ≤ z) :
        1 ≤ x^z ∧ x^z ≤ (1/8:ℝ)^(-k) := by
      constructor
      · simpa using rpow_le_rpow_of_nonpos (pos hx) hx.2 hz
      exact (rpow_le_rpow_of_nonpos (by norm_num) hx.1 hz).trans
        (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk)
    unfold ord2
    rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨hl,hr⟩ := hpow (3/2-1-1) 1 (by norm_num) (by norm_num)
      rw [rpow_neg (by norm_num : (0:ℝ) ≤ 1/8),rpow_one] at hr
      constructor <;> linarith
    · obtain ⟨hl,hr⟩ := hpow (2/3-1-1) 2 (by norm_num) (by norm_num)
      rw [rpow_neg (by norm_num : (0:ℝ) ≤ 1/8),rpow_two] at hr
      constructor <;> linarith
  · intro x hx y _ hxy
    have hz : q-1-1 ≤ 0 := by
      rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (pos hx) hxy hz) hpos.le

end Lumen.ParentPhases
end
