import PIParents

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}
open Lumen.WeightedParents
variable {q A B η : ℝ} {b n P T u v : ℕ}

def bad (D : ℕ) (η q A B : ℝ) (n b : ℕ) (w : ℕ → ℝ) :=
  (range n).filter (fun j => η*b ≤ total D q A B b w j)

variable (g : Grid q A B n b w)
include g

theorem total_sq (hp : 32*D ≤ P) (hb : P^5 ≤ b) :
    (P:ℝ)^2 * ∑ j ∈ range n, (total D q A B b w j)^2 ≤ 256*D^2*B*b^2 := by
  have hj (j : ℕ) (_ : j ∈ range n) :
      (total D q A B b w j)^2 ≤
        (2*(D:ℝ)) * ∑ k ∈ modes D, (score q A B b w j k)^2 := by
    simpa [total,mode_count] using
      sum_mul_sq_le_sq_mul_sq (modes D) (fun _ => (1:ℝ)) (score q A B b w j)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hj)
    (sq_nonneg (P:ℝ))).trans ?_
  rw [← mul_sum,sum_comm,mul_left_comm,mul_sum]
  have he := sum_le_sum (fun k hk => one_frequency g hp hb (k:=k) hk)
  rw [sum_const,nsmul_eq_mul,mode_count,Nat.cast_mul,Nat.cast_ofNat] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  ring

theorem few_bad (hp : 32*D ≤ P) (hb : P^5 ≤ b) (hη : 0 < η) :
    (P:ℝ)^2 * (#(bad D η q A B n b w):ℝ) * η^2 ≤ 256*D^2*B := by
  let E := bad D η q A B n b w
  have hE : ∑ _j ∈ E, (η*b)^2 ≤ ∑ j ∈ range n, (total D q A B b w j)^2 := by
    refine (sum_le_sum (s:=E) (g:=fun j => (total D q A B b w j)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    exact fun j hj => pow_le_pow_left₀ (by positivity) (mem_filter.mp hj).2 _
  rw [sum_const,nsmul_eq_mul] at hE
  have hb' : 0 < (b:ℝ) := by exact_mod_cast g.base
  apply le_of_mul_le_mul_right _ (pow_pos hb' 2)
  change (P:ℝ)^2 * (#E:ℝ) * η^2 * b^2 ≤ 256*D^2*B*b^2
  rw [show (P:ℝ)^2 * (#E:ℝ) * η^2 * b^2 = (P:ℝ)^2*((#E:ℝ)*(η*b)^2) by ring]
  exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans (total_sq g hp hb)

end Lumen.PhaseIntervals
end
