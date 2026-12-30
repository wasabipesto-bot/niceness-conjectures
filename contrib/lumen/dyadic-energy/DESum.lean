import DEPartition

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.DyadicEnergy
open Finset Real Lumen.Intervals Lumen.ShellEnergy
open scoped BigOperators Classical
variable {i j m L : ℕ} {R N w ξ : ℝ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}

theorem mass_partition (hs : S ⊆ frequencies L) :
    mass m R N ξ w S = ∑ j ∈ range (depth L), mass m R N ξ w (piece S j) := by
  simp_rw [by_frequency]
  exact partition hs (fun p => ∑ i ∈ range m, energy R N ξ w p.1 p.2 i)

theorem mass_clipped (L m : ℕ) (R N ξ w : ℝ) :
    mass m R N ξ w (frequencies L) =
      ∑ j ∈ range (depth L), mass m R N ξ w (clipped (2^j) L) := by
  simpa only [piece_full] using
    (mass_partition (m:=m) (R:=R) (N:=N) (ξ:=ξ) (w:=w)
      (show frequencies L ⊆ frequencies L from Subset.rfl))

theorem cost_mono (g : Grid m R N w) (h : i ≤ L) :
    rate m R w (root i) (root R) ≤ rate m R w (root L) (root R) :=
  rate_mono g.hr g.hw (root_nonneg _) (root_le (by positivity) (Nat.cast_le.mpr h))

theorem short_at (h : 24*(L:ℝ)*w ≤ 1) (hw : 0 < w) (hi : i ≤ L) :
    24*(i:ℝ)*w ≤ 1 :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi)
    (by norm_num)) hw.le).trans h

theorem piece_bound (g : Grid m R N w) (h : 24*(L:ℝ)*w ≤ 1)
    (hj : j ∈ range (depth L)) (ξ : ℝ) (S : Finset (ℤ × ℤ)) :
    mass m R N ξ w (piece S j) ≤ (2:ℝ)^j * rate m R w (root L) (root R) := by
  have hi := scale_le hj
  have hs : piece S j ⊆ band (2^j) := fun _ hp => (mem_filter.mp hp).2
  have hk : 0 < (2:ℕ)^j := by positivity
  have h1 := short_shell g hk (short_at h g.hw hi) hs ξ
  have h2 := mul_le_mul_of_nonneg_left (cost_mono g hi)
    (show 0 ≤ ((2^j:ℕ):ℝ) by positivity)
  have h3 := h1.trans h2
  rw [Nat.cast_pow,Nat.cast_ofNat] at h3
  exact h3

theorem band_sum (L : ℕ) :
    ∑ j ∈ range (depth L), (2:ℝ)^j = (2:ℝ)^depth L - 1 := by
  have he := geom_sum_mul (2:ℝ) (depth L)
  rw [show (2:ℝ)-1 = 1 by norm_num,mul_one] at he
  exact he

theorem band_sum_le (L : ℕ) : (2:ℝ)^depth L - 1 ≤ 2*(L:ℝ) := by
  by_cases h : L = 0
  · norm_num [h,depth]
  have ht : (2:ℝ)^(Nat.log 2 L) ≤ L := by exact_mod_cast Nat.pow_log_le_self 2 h
  rw [depth,ite_eq_right h,pow_succ]
  linarith only [ht]

/-- Preserve the exact sum of the shell radii at an arbitrary inclusive cutoff. -/
theorem dyadic_sum (g : Grid m R N w) (h : 24*(L:ℝ)*w ≤ 1)
    (hs : S ⊆ frequencies L) (ξ : ℝ) :
    mass m R N ξ w S ≤ ((2:ℝ)^depth L-1) * rate m R w (root L) (root R) := by
  rw [mass_partition hs,← band_sum,sum_mul]
  exact sum_le_sum fun _ hj => piece_bound g h hj ξ S

theorem subset_sum (g : Grid m R N w) (h : 24*(L:ℝ)*w ≤ 1)
    (hs : S ⊆ frequencies L) (ξ : ℝ) :
    mass m R N ξ w S ≤ 2*(L:ℝ) * rate m R w (root L) (root R) :=
  (dyadic_sum g h hs ξ).trans (mul_le_mul_of_nonneg_right (band_sum_le L)
    (rate_nonneg m g.hr g.hw (root_nonneg _) _))

theorem full_sum (g : Grid m R N w) (h : 24*(L:ℝ)*w ≤ 1) (ξ : ℝ) :
    mass m R N ξ w (frequencies L) ≤ 2*(L:ℝ) * rate m R w (root L) (root R) :=
  subset_sum g h Subset.rfl ξ

end Lumen.DyadicEnergy
end
