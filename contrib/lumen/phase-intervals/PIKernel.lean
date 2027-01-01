import SSBounds

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PhaseIntervals
open Finset Real Lumen.KL Lumen.Smoothing Lumen.Spectrum
open scoped Classical ComplexConjugate
variable {D j : ℕ} {S : Finset ℕ} {w x : ℕ → ℝ} {a l ρ y : ℝ}

def modes (D : ℕ) := (line D).erase 0

def fourier (S : Finset ℕ) (w x : ℕ → ℝ) (k : ℤ) :=
  ∑ i ∈ S, (w i : ℂ) * wave (k*x i)

def remainder (D : ℕ) (S : Finset ℕ) (w x : ℕ → ℝ) :=
  ∑ k ∈ modes D, ‖fourier S w x k‖

def node (D : ℕ) (S : Finset ℕ) (w x : ℕ → ℝ) (a : ℝ) (j : ℕ) :=
  ∑ i ∈ S, w i * weight D D (x i + a) j

theorem node_identity (hd : 0 < D) (S : Finset ℕ) (w x : ℕ → ℝ) (a : ℝ) (j : ℕ) :
    ((D * node D S w x a j : ℝ):ℂ) =
      ∑ k ∈ line D, (tent D k:ℂ)*wave (k*(a-j/(D:ℝ)))*fourier S w x k := by
  have hd' : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [node,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    complex_weight,fourier,mul_sum]
  rw [sum_comm (s:=line D)]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← mul_div_assoc,mul_assoc,
    mul_div_cancel_left₀ _ hd',mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [add_sub_assoc,mul_add,wave_add]
  ring

theorem zero_line (D : ℕ) : (0:ℤ) ∈ line D := by simp [line]

theorem node_upper (hd : 0 < D) (hw : ∀ i ∈ S, 0 ≤ w i) (x : ℕ → ℝ) (a : ℝ) (j : ℕ) :
    (D:ℝ)*node D S w x a j ≤ (∑ i ∈ S, w i) + remainder D S w x := by
  have hm : 0 ≤ ∑ i ∈ S, w i := sum_nonneg hw
  have he : fourier S w x 0 = ((∑ i ∈ S, w i : ℝ):ℂ) := by
    simp [fourier,wave]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,node_identity hd]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun k => ‖fourier S w x k‖) ?_).trans_eq ?_)
  · intro k _
    rw [norm_mul,norm_mul,unit_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (tent_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (tent_bounds _ _).2
  · rw [← add_sum_erase _ _ (zero_line D),he,Complex.norm_real,Real.norm_of_nonneg hm]
    rfl

end Lumen.PhaseIntervals
end
