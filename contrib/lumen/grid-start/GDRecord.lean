import GDStart
import GSLink

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

open Real Lumen.GridSize Lumen.WideCount
variable {p Q s : ℕ} {δ α M : ℝ}

theorem ample (hb : b = p*Q) (hb' : b = 10*s) (hδ : 0 < δ)
    (hq : (p:ℝ)^((7:ℝ)+δ) ≤ Q) (hα : 0 < α) (hs : minimum δ α ≤ s)
    (ht : 2*depth δ ≤ s) :
    8*(b:ℝ)^depth δ ≤ α*grid b p s := by
  obtain ⟨ht',ha⟩ := max_le_iff.mp hs
  have h64 := (depth_cost hδ ht').2
  have hx : 8 ≤ α*(b:ℝ) := by
    have hy := (div_le_iff₀ hα).mp (Nat.ceil_le.mp ha)
    have he : (s:ℝ) ≤ b := by exact_mod_cast (show s ≤ b by omega)
    exact hy.trans ((mul_le_mul_of_nonneg_right he hα.le).trans_eq (mul_comm _ _))
  have hf : (b:ℝ)^(depth δ+1) ≤ grid b p s := by
    refine le_trans ?_ (scales hb hb' hδ hq ht').2
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
    have hy : (depth δ:ℝ)+1 ≤ 3/4*(s:ℝ) := by
      have he : 4*(depth δ+1) ≤ 3*s := by omega
      have he' := Nat.cast_le (α:=ℝ) |>.mpr he
      push_cast at he'
      linarith
    push_cast
    exact hy.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (gap_bounds hδ).1.le) (by positivity))
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (b:ℝ)^depth δ)).trans
    (by rw [mul_assoc,← pow_succ']; exact mul_le_mul_of_nonneg_left hf hα.le)

/-- Reduce the shifted start of #342 to the continuous start in C4.38 §2. -/
theorem continuous_input (hb : b = p*Q) (hb' : b = 10*s) (hδ : 0 < δ)
    (hq : (p:ℝ)^((7:ℝ)+δ) ≤ Q) (hα : 0 < α) (hs : minimum δ α ≤ s)
    (ht : 2*depth δ ≤ s)
    (hM : 0 < M) (hg : startBase (GridSize.rate δ) ≤ b) (he : threshold M α ≤ b)
    (S : Finset ℕ)
    (hc : ∀ Z ⊆ range b, 7*s ≤ #Z → 2*α ≤ fraction b (depth δ) Z)
    (hi : ∀ Z ⊆ range b, 7*s ≤ #Z → ∀ ξ : ℝ, 0 ≤ ξ → ξ < 1 →
      increments b (#Z) (depth δ) s (GridSize.rate δ) M (share b Z (grid b p s) ξ)) :
    let L := GridSize.rows α (grid b p s) s
    0 < L ∧ α*grid b p s/(16*4^s) ≤ (L:ℝ) ∧ Cube.prefixCount p Q b s L S := by
  obtain ⟨_,_,_,ht',_,h5,_⟩ := sizes hb hb' hδ hq hα hs
  have h64 := (depth_cost hδ ht').2
  apply prefix_rows hb hb' hδ hq hα hs hM hg he S
  intro Z hz hn ξ h0 h1
  exact ⟨start (by omega) h5 hz (by omega) hα (hc Z hz hn) (ample hb hb' hδ hq hα hs ht) ξ,
    hi Z hz hn ξ h0 h1⟩

end Lumen.GridStart
end
