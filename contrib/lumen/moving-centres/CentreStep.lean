import Coordinates

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Lumen.Family
open scoped BigOperators Classical

variable {p R i j b : ℕ}

theorem first_step (z : Test p R) (hi : 2*(i+1) ≤ p*R) :
    center i z - center (i+1) z ∈
      Set.Icc 0 (amp z * (#(active z i) * step (p*R))) := by
  have ht := variation univ
    (fun q => (coord_range z q hi).1) (fun q => coord_le z q (Nat.le_succ i))
    (fun q => (coord_range z q (by omega : 2*i ≤ p*R)).2)
  rw [total_delta] at ht
  rw [factored,factored,← mul_sub]
  exact ⟨mul_nonneg (amp_range z).1 ht.1,mul_le_mul_of_nonneg_left ht.2 (amp_range z).1⟩

theorem block_bound (z : Test p R) (hj : j ≤ i) (hi : 2*i ≤ p*R) :
    center j z - center i z ∈
      Set.Icc 0 (amp z * (z.arity * (((i-j:ℕ):ℝ) * step (p*R)))) := by
  have ht := variation univ (fun q => (coord_range z q hi).1)
    (fun q => coord_le z q hj) (fun q => (coord_range z q (by omega : 2*j ≤ p*R)).2)
  have hu : (∑ q, (coord z j q - coord z i q)) ≤
      z.arity * (((i-j:ℕ):ℝ) * step (p*R)) := by
    simpa using sum_le_card_nsmul univ (fun q => coord z j q - coord z i q)
      (((i-j:ℕ):ℝ) * step (p*R)) (fun q _ => coord_bound z q hj)
  rw [factored,factored,← mul_sub]
  exact ⟨mul_nonneg (amp_range z).1 ht.1,
    mul_le_mul_of_nonneg_left (ht.2.trans hu) (amp_range z).1⟩

/-- i is the shorter depth and j is the depth at the start of the block. -/
def linear (z : Test p R) (j i : ℕ) :=
  2 * (#(active z i) : ℝ) * center j z / ((p*R:ℕ) * density (p*R) j : ℝ)

def budget (z : Test p R) (j i : ℕ) :=
  4 * amp z * (#(active z i) : ℝ) * ((z.arity : ℝ)-1) *
    ((i+1-j:ℕ):ℝ) / ((p*R:ℕ):ℝ)^2

theorem correction (z : Test p R) (hj : j ≤ i) (hi : 2*(i+1) ≤ p*R) :
    linear z j i - (center i z - center (i+1) z) ∈ Set.Icc 0 (budget z j i) := by
  let b := p*R
  have hd : 0 < density b j := strict (by unfold b; omega)
  let c := fun q : Fin z.arity =>
    (coord z i q - coord z (i+1) q) / density b j
  have hc : ∀ q, c q * coord z j q = coord z i q - coord z (i+1) q := by
    intro q
    unfold c
    by_cases h : moves z i q
    · rw [(moving z q hj h).1, div_mul_cancel₀ _ hd.ne']
    · rw [fixed z q h,sub_self,zero_div,zero_mul]
  have t := remainder univ c (((i+1-j:ℕ):ℝ)*step b)
    (fun q => (coord_range z q hi).1) (fun q => coord_le z q (Nat.le_succ i))
    (fun q => coord_le z q hj) (fun q => (coord_range z q (by omega : 2*j ≤ p*R)).2)
    (fun q => coord_bound z q (by omega : j ≤ i+1)) hc
  have ec : (∑ q, c q) = (#(active z i) * step b) / density b j := by
    simp only [c,div_eq_mul_inv,← sum_mul,total_delta,b]
  rw [total_delta,ec,card_univ,Fintype.card_fin] at t
  have el : linear z j i - (center i z - center (i+1) z) =
      amp z * ((#(active z i) * step b) / density b j * (∏ q, coord z j q) -
        ((∏ q, coord z i q) - ∏ q, coord z (i+1) q)) := by
    unfold linear step b
    rw [factored,factored,factored]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [el]
  refine ⟨mul_nonneg (amp_range z).1 t.1, (mul_le_mul_of_nonneg_left t.2
    (amp_range z).1).trans (le_of_eq ?_)⟩
  unfold budget step b
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end Lumen.Moving
end
