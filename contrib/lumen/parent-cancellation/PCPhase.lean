import PCDecompose

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Parent
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {P L T D b m : ℕ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

theorem coord_bound (hP : 0 < P) (hL : 0 < L) {x : ℕ} (hx : x < L)
    {a : ℤ} (ha : |a| ≤ (T:ℤ)) : |(a:ℝ)*(x/((P*L:ℕ):ℝ))| ≤ (T:ℝ)/P := by
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ x/((P*L:ℕ):ℝ)),Nat.cast_mul]
  have h1 : |(a:ℝ)| ≤ (T:ℝ) := by exact_mod_cast ha
  have h2 : (x:ℝ) ≤ (L:ℝ) := by exact_mod_cast hx.le
  calc
    _ ≤ (T:ℝ)*((L:ℝ)/(P*L)) := by gcongr
    _ = _ := by field_simp

theorem diff_bound (hP : 0 < P) (hL : 0 < L) (hk : k ∈ box (T+1))
    {j : Idx} (hj : j ∈ nodes L) :
    ‖diff P L k j‖ ≤ 4*π*T/P := by
  obtain ⟨hx,hy⟩ := coords hk
  simp only [nodes,mem_product,mem_range] at hj
  rw [diff,RCLike.norm_conj,character,point,Lumen.Fejer.chord_norm]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_of_pos pi_pos]
  have e := (abs_add_le _ _).trans
    (add_le_add (coord_bound hP hL hj.1 hx) (coord_bound hP hL hj.2 hy))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e pi_pos.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem slice_energy (hP : 0 < P) (hL : 0 < L) (hT : 2*T < P)
    (f : ℝ × ℝ → ℂ) {j : Idx} (hj : j ∈ nodes L) :
    (∑ k ∈ box (T+1), ‖hat P (slice P L f j) k * diff P L k j‖^2) ≤
      (4*π*T/P)^2 * ((∑ u ∈ nodes P, ‖slice P L f j u‖^2) / (P:ℝ)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bessel hT _) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (diff_bound hP hL hk hj) _) (sq_nonneg _)

end Lumen.Parent
end
