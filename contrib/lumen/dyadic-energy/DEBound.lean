import DESum

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DyadicEnergy
open Finset Real Lumen.Intervals Lumen.ShellEnergy
open scoped BigOperators Classical
variable {i j m L : ℕ} {R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by
    unfold reciprocal
    positivity)

theorem block_le {n : ℕ} (hn : 0 < n) :
    harmonic (n-1+n) ≤ harmonic (n-1)+1 := by
  unfold harmonic
  rw [sum_range_add]
  refine add_le_add_right ?_ _
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i ∈ range n, (1:ℝ)/n := by
      apply sum_le_sum
      intro i _
      unfold reciprocal
      refine div_le_div_of_nonneg_left zero_le_one hp ?_
      exact_mod_cast (show n ≤ n-1+i+1 by omega)
    _ = 1 := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self hp.ne']

theorem harmonic_power (j : ℕ) : harmonic (2^j-1) ≤ (j:ℝ) := by
  induction j with
  | zero => simp [harmonic]
  | succ j ih =>
    have hp : 0 < (2:ℕ)^j := by positivity
    rw [pow_succ,show 2^j*2-1 = 2^j-1+2^j by omega,Nat.cast_succ]
    exact (block_le hp).trans (add_le_add_left ih 1)

theorem harmonic_log (m : ℕ) : harmonic m ≤ (depth m:ℝ) :=
  (harmonic_mono (show m ≤ 2^depth m - 1 by have := cutoff_lt m; omega)).trans
    (harmonic_power _)

def upper (m L : ℕ) (R w : ℝ) :=
  2*(L:ℝ) * ((32448+194688*(depth m:ℝ))/(w^2*R) +
    6912*(root L)^5/(w*R^2) + 61406100*π^2/(w*(root R)^2))

theorem log_bound (g : Grid m R N w) (h : 24*(L:ℝ)*w ≤ 1)
    (hs : S ⊆ frequencies L) (ξ : ℝ) : mass m R N ξ w S ≤ upper m L R w := by
  have hr := g.hr
  have hw := g.hw
  refine (subset_sum g h hs ξ).trans ?_
  unfold rate upper
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
    (div_le_div_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (harmonic_log m) (by norm_num)) _) (by positivity)) _) _)
    (by positivity)

/-- The precise cutoff 2D in C4.37 (2). -/
theorem twice_cutoff (g : Grid m R N w) (D : ℕ) (h : 48*(D:ℝ)*w ≤ 1) (ξ : ℝ) :
    mass m R N ξ w (frequencies (2*D)) ≤ upper m (2*D) R w := by
  apply log_bound g _ Subset.rfl ξ
  push_cast
  linarith only [h]

end Lumen.DyadicEnergy
end
