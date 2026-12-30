import PTParseval

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.PolyTest
open Finset Real Lumen.NearVertex Lumen.Intervals
open Lumen.ShellEnergy Lumen.DyadicEnergy Lumen.Saving
open Lumen.KL (wave wave_add wave_int unit_wave phase)
open scoped BigOperators Classical ComplexConjugate
variable {q L M i b d : ℕ} {R N w ξ c γ : ℝ} {p k : ℤ × ℤ}

variable {a : ℤ × ℤ → ℂ}

def curve (R t : ℝ) : ℝ × ℝ := (R*t^2,R*t^3)

def localMean (R N ξ w : ℝ) (i : ℕ) (f : ℝ × ℝ → ℂ) :=
  (∑ j ∈ window ξ N (start w i) w, f (curve R (sample ξ N j))) /
    (#(window ξ N (start w i) w):ℂ)

theorem window_pos (g : Grid M R N w) (ξ x : ℝ) : 0 < #(window ξ N x w) := by
  have h : 0 < (#(window ξ N x w):ℝ) := by
    linarith only [g.hnw,(abs_lt.mp (window_card g.hn g.hw ξ x)).1]
  exact_mod_cast h

theorem char_curve (R N ξ : ℝ) (k : ℤ × ℤ) (j : ℤ) :
    character k (curve R (sample ξ N j)) = term R N ξ k.1 k.2 j := by
  unfold character curve term phase
  dsimp only
  congr 1
  ring

theorem expand (R N ξ w : ℝ) (i L : ℕ) (a : ℤ × ℤ → ℂ) :
    localMean R N ξ w i (poly L a) =
      ∑ p ∈ box (L+1), a p * average R N ξ (start w i) w p.1 p.2 := by
  unfold localMean poly average
  simp_rw [char_curve,div_eq_mul_inv]
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun p _ => by rw [← mul_sum,mul_assoc]

theorem no_origin (L : ℕ) : (box (L+1)).erase (0,0) = frequencies L := by
  ext p
  rw [mem_erase,mem_box,mem_frequencies,nonzero]
  exact and_congr_right fun _ => by omega

theorem centered (g : Grid M R N w) (ξ : ℝ) (i L : ℕ) (a : ℤ × ℤ → ℂ) :
    localMean R N ξ w i (poly L a) - a (0,0) =
      ∑ p ∈ frequencies L, a p * average R N ξ (start w i) w p.1 p.2 := by
  have h0 : average R N ξ (start w i) w 0 0 = 1 := by
    have hz (j : ℤ) : term R N ξ 0 0 j = 1 :=
      (char_curve R N ξ (0,0) j).symm.trans (char_zero _)
    simp only [average,hz,sum_const,nsmul_eq_mul,mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (window_pos g ξ _).ne')
  rw [expand,← no_origin,← sum_erase_add _ _ (zero_in L)]
  dsimp only
  rw [h0,mul_one,add_sub_cancel_right]

theorem complex_cs {α : Type*} (s : Finset α) (a z : α → ℂ)
    (ha : ∑ p ∈ s, ‖a p‖^2 ≤ 1) :
    ‖∑ p ∈ s, a p*z p‖^2 ≤ ∑ p ∈ s, ‖z p‖^2 := by
  have h := norm_sum_le s (fun p => a p*z p)
  simp_rw [norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq s (fun p => ‖a p‖) (fun p => ‖z p‖)).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ha)

theorem local_square (g : Grid M R N w) (ha : ∀ z, ‖poly L a z‖ ≤ 1) (ξ : ℝ) (i : ℕ) :
    ‖localMean R N ξ w i (poly L a) - a (0,0)‖^2 ≤
      ∑ p ∈ frequencies L, ‖average R N ξ (start w i) w p.1 p.2‖^2 := by
  rw [centered g]
  apply complex_cs (frequencies L) a (fun p => average R N ξ (start w i) w p.1 p.2)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    (energy_le ha)

end Lumen.PolyTest
end
