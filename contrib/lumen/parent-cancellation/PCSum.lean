import PCPhase

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Parent
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Spectrum
open Lumen.KL (wave wave_add)
open scoped BigOperators Classical ComplexConjugate
variable {P L T D b m : ℕ} {k : ℤ × ℤ} {f : ℝ × ℝ → ℂ}

def input (q : ℕ) (f : ℝ × ℝ → ℂ) :=
  (∑ v ∈ nodes q, ‖f (point q v)‖^2) / (q:ℝ)^2

def low (q D T : ℕ) (f : ℝ × ℝ → ℂ) :=
  ∑ k ∈ box (T+1), ‖coeff q D f k‖^2

theorem separated (hP : 0 < P) (hL : 0 < L) (hT : 2*T < P)
    (h : Centered P L f) (D : ℕ) :
    low (P*L) D T f ≤ (4*π*T/P)^2 * input (P*L) f := by
  calc
    _ ≤ ∑ k ∈ box (T+1), (∑ j ∈ nodes L,
        ‖hat P (slice P L f j) k * diff P L k j‖^2) / (L:ℝ)^2 := by
      refine sum_le_sum fun k _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (contracts _ _ _ _) _).trans ?_
      rw [decompose hP hL h]
      exact square_mean hL _
    _ = (∑ j ∈ nodes L, ∑ k ∈ box (T+1),
        ‖hat P (slice P L f j) k * diff P L k j‖^2) / (L:ℝ)^2 := by
      simp_rw [div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
    _ ≤ (∑ j ∈ nodes L, (4*π*T/P)^2 *
        ((∑ u ∈ nodes P, ‖slice P L f j u‖^2) / (P:ℝ)^2)) / (L:ℝ)^2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun j hj => slice_energy hP hL hT f hj)
        (sq_nonneg _)
    _ = _ := by
      unfold input slice
      rw [group P L hL (fun v => ‖f (point (P*L) v)‖^2),← mul_sum,Nat.cast_mul]
      simp_rw [div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
      ring

theorem mono_box {S : ℕ} (h : T ≤ S) : box (T+1) ⊆ box (S+1) := by
  intro k hk
  rw [mem_box] at hk ⊢
  omega

theorem full (hd : 0 < D) {q : ℕ} (hq : D ≤ q) (T : ℕ) (f : ℝ × ℝ → ℂ) :
    low q D T f ≤ input q f := by
  refine le_trans ?_ (energy hd hq f)
  rcases le_total T D with h|h
  · exact sum_le_sum_of_subset_of_nonneg (mono_box h) fun _ _ _ => sq_nonneg _
  · refine le_of_eq (sum_subset (mono_box h) ?_).symm
    intro k _ hn
    have hk : D ≤ k.1.natAbs ∨ D ≤ k.2.natAbs := by
      rw [mem_box,height,← Int.natCast_natAbs,← Int.natCast_natAbs] at hn
      omega
    simp [vanishes hk]

/-- No separation hypothesis and no factor counting the modes. -/
theorem low_energy (hP : 0 < P) (hL : 0 < L) (hd : 0 < D) (hq : D ≤ P*L)
    (h : Centered P L f) (T : ℕ) :
    low (P*L) D T f ≤ (4*π*T/P)^2 * input (P*L) f := by
  by_cases hT : 2*T < P
  · exact separated hP hL hT h D
  refine (full hd hq T f).trans ?_
  have hpi : 1 ≤ π / 2 := by
    have e : |sin (π/2)| ≤ |π/2| := Real.abs_sin_le_abs
    rwa [sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at e
  have hp : (P:ℝ) ≤ 2*T := by exact_mod_cast le_of_not_gt hT
  have ha : 1 ≤ 4*π*T/P := by
    rw [le_div_iff₀ (by positivity),one_mul]
    nlinarith [mul_nonneg (show 0 ≤ π-2 by linarith) (Nat.cast_nonneg (α:=ℝ) T)]
  exact le_mul_of_one_le_left (by unfold input; positivity) (one_le_pow₀ ha)

end Lumen.Parent
end
