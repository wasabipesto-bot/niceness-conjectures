import KLDiscrete

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

open Complex (I)

def turn (m : ℕ) (δ : ℝ) (j : ℕ) :=
  if j ≤ m then (j:ℝ)*δ else (m:ℝ)*δ + ((j:ℝ)-m)*(1-δ)

theorem increments (m : ℕ) (δ : ℝ) (j : ℕ) :
    step (turn m δ) 0 j = if j < m then δ else 1-δ := by
  unfold step turn
  split_ifs <;> try omega
  all_goals try rw [show j = m by omega]
  all_goals push_cast
  all_goals ring

theorem admissible (m : ℕ) (hd' : δ ≤ 1/2) :
    (∀ j, Inside δ (step (turn m δ) 0 j)) ∧ Monotone (step (turn m δ) 0) := by
  constructor
  · intro j
    rw [increments]
    split <;> exact ⟨by linarith,by linarith⟩
  · intro j k hjk
    rw [increments,increments]
    split_ifs <;> first | omega | linarith

theorem wave_at_turn {m : ℕ} (h : (2*(m:ℝ)+1)*δ = 1) :
    wave (turn m δ m) = -Complex.exp (↑(-(π*δ))*I) := by
  rw [turn,ite_eq_left le_rfl,wave,show 2*π*(↑m*δ) = π + -(π*δ) by
    linear_combination π * h]
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]

theorem combine (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ‖coeff δ + (coeff (1-δ)-coeff δ)*(-Complex.exp (↑(-(π*δ))*I)) -
      (coeff (1-δ)-1)‖ = bound δ := by
  let z := Complex.exp (↑(-(π*δ))*I)
  have h₁ : coeff (1-δ) = 1 - coeff δ := by
    unfold coeff
    rw [reflected,Complex.ofReal_neg]
    ring
  have h₂ : coeff δ = I*z*(edge δ:ℂ) := by
    rw [(half_turn hd (strip_self hd')).1,edge,Complex.ofReal_div,Complex.ofReal_one]
    unfold z
    ring
  have h₃ : coeff (1-δ) - coeff δ = -(q δ:ℂ)*I := by
    rw [h₁,coeff]
    ring
  have he : coeff δ + (coeff (1-δ)-coeff δ)*(-z) - (coeff (1-δ)-1) =
      I*z*(bound δ:ℂ) := by
    rw [h₃,h₁,h₂,bound,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_I,show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (at_least_one hd hd'))]

theorem sharp {m : ℕ} (hm : 1 ≤ m) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (h : (2*(m:ℝ)+1)*δ = 1) :
    ‖∑ j ∈ range (2*m+1), wave (turn m δ j)‖ = q (δ/2) := by
  let u := step (turn m δ) 0
  let z := fun j => wave (turn m δ j)
  have ht := telescope (n:=2*m-1) (u:=u) (z:=z)
    (fun j _ => pair hd j ((admissible m hd').1 j))
  rw [show 2*m-1+2 = 2*m+1 by omega,show 2*m-1+1 = 2*m by omega] at ht
  have hv : (∑ j ∈ range (2*m-1), (coeff (u (j+1))-coeff (u j))*z (j+1)) =
      (coeff (1-δ)-coeff δ)*z m := by
    rw [sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega))]
    · unfold u
      rw [Nat.sub_add_cancel hm,increments,increments,ite_eq_right (by omega),ite_eq_left (by omega)]
    · intro j _ hj
      have hu : u (j+1) = u j := by
        unfold u
        rw [increments,increments]
        split_ifs <;> first | rfl | omega
      rw [hu,sub_self,zero_mul]
  have hz : z 0 = 1 := by simp [z,turn,wave]
  have hz' : z (2*m) = 1 := by
    have he : turn m δ (2*m) = (m:ℝ) := by
      rw [turn,ite_eq_right (by omega)]
      push_cast
      ring
    unfold z
    rw [he,← Int.cast_natCast m,wave_int]
  have hu : u 0 = δ := by unfold u; rw [increments,ite_eq_left (show 0 < m from hm)]
  have hu' : u (2*m-1) = 1-δ := by unfold u; rw [increments,ite_eq_right (by omega)]
  change ‖∑ j ∈ range (2*m+1), z j‖ = _
  rw [ht,hv,hz,hz',hu,hu',mul_one,mul_one,← bound_half hd hd']
  unfold z
  rw [wave_at_turn h]
  exact combine hd hd'

end Lumen.KL
end
