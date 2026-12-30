import KLTelescope

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

variable {f : ℕ → ℝ} {a : ℤ}

def step (f : ℕ → ℝ) (a : ℤ) (j : ℕ) := f (j+1)-f j-a

theorem pair (hd : 0 < δ) (j : ℕ) (hu : Inside δ (step f a j)) :
    coeff (step f a j) * wave (f (j+1)) = (coeff (step f a j)-1)*wave (f j) := by
  have he : wave (f (j+1)) = wave (step f a j) * wave (f j) := by
    conv_lhs => rw [show f (j+1) = (step f a j + a) + f j by unfold step; ring]
    rw [wave_add,wave_add,wave_int,mul_one]
  rw [he,← mul_assoc,chord hd hu]

/-- n points, with no condition at all on an increment beyond the last point. -/
theorem discrete (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hf : ∀ j, j+1 < n → Inside δ (step f a j))
    (ho : (∀ j, j+2 < n → step f a j ≤ step f a (j+1)) ∨
          (∀ j, j+2 < n → step f a (j+1) ≤ step f a j)) :
    ‖∑ j ∈ range n, wave (f j)‖ ≤ bound δ := by
  cases n with
  | zero =>
    rw [sum_range_zero,norm_zero]
    exact zero_le_one.trans (at_least_one hd hd')
  | succ n =>
    cases n with
    | zero =>
      rw [sum_range_one,unit_wave]
      exact at_least_one hd hd'
    | succ m =>
      have hu (j : ℕ) (hj : j ≤ m) := hf j (by omega)
      refine estimate (n:=m) (u:=step f a) (z:=fun j => wave (f j)) hd hu ?_
        (fun j => unit_wave _) (fun j hj => pair hd j (hu j hj))
      exact ho.imp (fun h j hj => h j (by omega)) (fun h j hj => h j (by omega))

theorem first_difference (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hf : ∀ j, j+1 < n → (a:ℝ)+δ ≤ f (j+1)-f j ∧ f (j+1)-f j ≤ a+1-δ)
    (ho : (∀ j, j+2 < n → f (j+1)-f j ≤ f (j+2)-f (j+1)) ∨
          (∀ j, j+2 < n → f (j+2)-f (j+1) ≤ f (j+1)-f j)) :
    ‖∑ j ∈ range n, wave (f j)‖ ≤ q (δ/2) ∧ q (δ/2) ≤ 2/(π*δ) := by
  rw [← bound_half hd hd']
  refine ⟨discrete (a:=a) hd hd' ?_ ?_,explicit hd hd'⟩
  · intro j hj
    unfold Inside step
    constructor <;> linarith only [(hf j hj).1,(hf j hj).2]
  · exact ho.imp (fun h j hj => sub_le_sub (h j hj) le_rfl)
      (fun h j hj => sub_le_sub (h j hj) le_rfl)

end Lumen.KL
end
