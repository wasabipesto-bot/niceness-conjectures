import PTOrtho

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Smoothing
open Finset Real Lumen.Fejer
open Lumen.KL (wave unit_wave wave_add wave_int)
open scoped BigOperators Classical ComplexConjugate
variable {D q H a b : ℕ} {x y ρ : ℝ}

def basis (q a j : ℕ) := wave (-(a:ℝ)*((j:ℝ)/q))

def values (q D : ℕ) (c : ℕ → ℂ) (j : ℕ) :=
  ∑ a ∈ range D, c a * basis q a j

theorem orthogonal (hq : D ≤ q) (ha : a ∈ range D) (hb : b ∈ range D) :
    ∑ j ∈ range q, basis q a j * conj (basis q b j) =
      if a = b then (q:ℂ) else 0 := by
  have e (j : ℕ) : basis q a j * conj (basis q b j) =
      wave (j * ((↑((b:ℤ)-a):ℝ)/q)) := by
    rw [basis,basis,cross]
    push_cast
    congr 1
    ring
  simp_rw [e]
  by_cases h : a = b
  · subst b
    simp [show wave 0 = 1 by simpa using wave_int 0]
  rw [ite_eq_right h]
  rw [mem_range] at ha hb
  exact PolyTest.block_zero (by omega : (b:ℤ)-a ≠ 0) (abs_lt.mpr ⟨by omega,by omega⟩)

theorem coefficient (hq : D ≤ q) (hb : b ∈ range D) (c : ℕ → ℂ) :
    ∑ j ∈ range q, values q D c j * conj (basis q b j) = c b * q := by
  unfold values
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ range D, c a * (if a = b then (q:ℂ) else 0) := by
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_sum,orthogonal hq ha hb]
    _ = _ := by simp [mul_ite,hb]

theorem squares (hq : D ≤ q) (c : ℕ → ℂ) :
    ∑ j ∈ range q, ‖values q D c j‖^2 = (∑ a ∈ range D, ‖c a‖^2) * q := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sum,Complex.ofReal_natCast]
  have h (j : ℕ) : (↑(‖values q D c j‖^2):ℂ) =
      ∑ a ∈ range D, conj (c a) * (values q D c j * conj (basis q a j)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    conv_lhs => rhs; rw [values,map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [h]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_sum,coefficient hq ha,← mul_assoc,Complex.conj_mul',Complex.ofReal_pow]

theorem block_values (q D j : ℕ) (x : ℝ) :
    block D (x-(j:ℝ)/q) = values q D (fun a => wave (a*x)) j := by
  unfold block values basis
  refine sum_congr rfl fun a _ => ?_
  rw [← wave_add]
  congr 1
  ring

theorem block_sum (hq : D ≤ q) (x : ℝ) :
    ∑ j ∈ range q, ‖block D (x-(j:ℝ)/q)‖^2 = (D:ℝ)*q := by
  simp_rw [block_values]
  rw [squares hq]
  simp [unit_wave]

end Lumen.Smoothing
end
