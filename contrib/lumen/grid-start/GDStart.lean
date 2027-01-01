import GDCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.GridStart
open Finset MeasureTheory Lumen.NearVertex Lumen.UniformTransfer Lumen.GridRows
open scoped Classical
variable {b T k : ℕ} {N ξ a c t : ℝ} {Z : Finset ℕ} {S : Set ℝ} {J : Finset ℤ}

open Lumen.Endpoint

theorem proportions (hb : 0 < b) (hn : 5 ≤ N) (T : ℕ) (Z : Finset ℕ) (ξ : ℝ) :
    |(#(good b T Z N ξ):ℝ) / #(wide N ξ) - fraction b T Z| ≤ 8*(b:ℝ)^T/N := by
  have hn0 : 0 < N := by linarith
  have he := band_error hn0 ξ
  have hw : N/4 ≤ (#(wide N ξ):ℝ) := by linarith [(abs_le.mp he).1]
  have hpos : 0 < (#(wide N ξ):ℝ) := by linarith
  have hx := discrepancy hb hn0 T Z ξ
  obtain ⟨hf,hf'⟩ := fraction_bounds b T Z
  have hmul : |((#(wide N ξ):ℝ)-N*(99/200))*fraction b T Z| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hf]
    exact (mul_le_mul he hf' hf zero_le_one).trans_eq (one_mul _)
  have hvol : N*(99/200)*fraction b T Z = N*volume.real (clean b T Z) := by
    unfold fraction
    ring
  rw [sub_mul,hvol] at hmul
  have hdiff := abs_sub_le (#(good b T Z N ξ):ℝ) (N*volume.real (clean b T Z))
    ((#(wide N ξ):ℝ)*fraction b T Z)
  rw [abs_sub_comm (N*_)] at hdiff
  rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hw).trans ?_
  rw [div_le_div_iff₀ (by positivity) hn0]
  have h : |(#(good b T Z N ξ):ℝ)-(#(wide N ξ):ℝ)*fraction b T Z| ≤ 2*(b:ℝ)^T :=
    by linarith only [hx,hmul,hdiff]
  exact (mul_le_mul_of_nonneg_right h hn0.le).trans_eq (by ring)

theorem start {α : ℝ} (hb : 0 < b) (hn : 5 ≤ N) (hz : Z ⊆ range b) (ht : 2*T ≤ #Z)
    (ha : 0 < α) (hs : 2*α ≤ fraction b T Z) (hg : 8*(b:ℝ)^T ≤ α*N) (ξ : ℝ) :
    α ≤ ((#(good b T Z N ξ):ℝ) / #(wide N ξ)) / normalizer b (#Z) T := by
  have h0 : 0 < (#Z).descFactorial (2*T) := Nat.descFactorial_pos.mpr ht
  have hp : 0 < normalizer b (#Z) T := by unfold normalizer; positivity
  have hle : #Z ≤ b := (card_le_card hz).trans_eq (card_range _)
  have hm : normalizer b (#Z) T ≤ 1 := by
    rw [normalizer,div_le_one (by positivity)]
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hle _)
  have hd := (abs_le.mp ((proportions hb hn T Z ξ).trans ((div_le_iff₀ (by linarith)).mpr hg))).1
  rw [le_div_iff₀ hp]
  exact (mul_le_of_le_one_right ha.le hm).trans (by linarith only [hs,hd])

end Lumen.GridStart
end
