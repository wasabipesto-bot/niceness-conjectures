import STMove

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Sampled
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ} {F : ℝ × ℝ → ℂ}

theorem power_change (hH : 0 < H) (hs : Small F) (hf : Regular D F)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : |t-u| ≤ w) (β : ℝ) (z : ℝ × ℝ) :
    ‖powerTest H β F t z - powerTest H β F u z‖ ≤ cost D H β w := by
  rw [powerTest,powerTest,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h1 := add_le_add (Translate.small hH hs β t z) (Translate.small hH hs β u z)
  have h2 := (abs_norm_sub_norm_le _ _).trans (shift_diff hH hf ht hu hw β z)
  apply (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans_eq
  unfold cost
  ring

theorem avg_change {α : Type*} (s : Finset α) (f g : α → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ j ∈ s, ‖f j - g j‖ ≤ B) :
    ‖(∑ j ∈ s, f j) / (#s:ℂ) - (∑ j ∈ s, g j) / (#s:ℂ)‖ ≤ B := by
  rcases s.eq_empty_or_nonempty with he|hne
  · simpa [he] using hb
  have hp := card_pos.mpr hne
  rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem diagonal_change (hH : 0 < H) (hs : Small (poly D a)) (hf : Regular D (poly D a))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hw : |t-u| ≤ w) (β : ℝ) :
    ‖(diagonal D H β t a:ℂ) - (diagonal D H β u a:ℂ)‖ ≤ cost D H β w := by
  let q := 2*D+1
  have hq : 2*D < q := Nat.lt_succ_self _
  have hn : (#(nodes q):ℂ) = (q:ℂ)^2 := by simp [nodes,card_product,sq]
  have hp := (abs_nonneg _).trans hw
  rw [← grid_mean hq,← grid_mean hq,quadrature,quadrature,← hn]
  exact avg_change (nodes q) _ _ (by unfold cost; positivity)
    fun _ _ => power_change hH hs hf ht hu hw β _

end Lumen.Sampled
end
