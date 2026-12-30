import KLStrip
import Mathlib.Tactic.LinearCombination

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.KL
open Finset Real
open scoped BigOperators
variable {x y δ : ℝ} {n : ℕ}

open Complex (I)

def wave (x : ℝ) := Complex.exp (↑(2*π*x) * I)
def coeff (x : ℝ) := (1 + (q x : ℂ)*I)/2

theorem unit_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,wave,wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_int (a : ℤ) : wave a = 1 := by
  unfold wave
  push_cast
  rw [show 2*(π:ℂ)*a*I = a*(2*π*I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I a

theorem half_turn (hd : 0 < δ) (hx : Inside δ x) :
    coeff x = I * Complex.exp (↑(-(π*x)) * I) / (↑(2*sin (π*x)) : ℂ) ∧
    coeff x - 1 = I * Complex.exp (↑(π*x) * I) / (↑(2*sin (π*x)) : ℂ) := by
  have hs : (sin (π*x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sine_pos hd hx).ne'
  unfold coeff q
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin,cos_neg,sin_neg]
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_neg]
  constructor <;> field_simp
  · linear_combination (sin (π*x) : ℂ) * Complex.I_sq
  · linear_combination -(sin (π*x) : ℂ) * Complex.I_sq

theorem lengths (hd : 0 < δ) (hx : Inside δ x) :
    ‖coeff x‖ = edge x ∧ ‖coeff x - 1‖ = edge x := by
  obtain ⟨ha,hb⟩ := half_turn hd hx
  have hh (t : ℝ) :
      ‖I * Complex.exp (↑t * I) / (↑(2*sin (π*x)) : ℂ)‖ = edge x := by
    rw [norm_div,norm_mul,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) (sine_pos hd hx))]
    rfl
  constructor
  · rw [ha,hh]
  · rw [hb,hh]

theorem chord (hd : 0 < δ) (hx : Inside δ x) :
    coeff x * wave x = coeff x - 1 := by
  obtain ⟨ha,hb⟩ := half_turn hd hx
  rw [hb,ha,wave,div_mul_eq_mul_div,mul_assoc,← Complex.exp_add,← add_mul,
    ← Complex.ofReal_add,show -(π*x)+2*π*x = π*x by ring]

theorem distance (x y : ℝ) : ‖coeff y - coeff x‖ = |q y - q x| / 2 := by
  have he : coeff y - coeff x = ↑(q y-q x) * I / (↑(2:ℝ) : ℂ) := by
    unfold coeff
    push_cast
    ring
  rw [he,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]

end Lumen.KL
end
