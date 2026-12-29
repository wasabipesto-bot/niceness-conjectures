import Couple

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Adjacent
open Finset Lumen.Bins Lumen.Law
open scoped BigOperators Classical

variable {p R m k n : ℕ} [NeZero p] [NeZero R]

theorem nonneg (d : Path p R) (n : ℕ) : 0 ≤ mass d n := by
  unfold mass
  split
  · apply prod_nonneg
    intro i _
    unfold weight
    split <;> positivity
  · exact le_rfl

theorem odds_average (hc : p.Coprime R) {d : Path p R} (hd : legal d n)
    (w : DigitWord p R m) (hk : k < m) :
    (𝔼 a : Fin p, odds d n (digit (shift w k a.val) k)) =
      if used d n (offset p R (digit w k)) < p/2 then 1 else 0 := by
  let c := offset p R (digit w k)
  let f := fun a : Fin p => digit (shift w k a.val) k
  have hi : Set.InjOn f (↑(univ : Finset (Fin p)) : Set (Fin p)) :=
    (distinct hc w hk).injOn
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_mul_inv, sum_mul]
  have hs : (∑ a : Fin p, odds d n (f a) * (p:ℝ)⁻¹) =
      ∑ x ∈ binSet p R c, if x ∈ spare d n c ∧ used d n c < p/2
        then 1 / (#(spare d n c) : ℝ) else 0 := by
    unfold c
    rw [← full_bin hc w hk, sum_image hi]
    apply sum_congr rfl
    intro a _
    rw [← div_eq_mul_inv]
    exact probability hd w hk a
  change (∑ a : Fin p, odds d n (f a) * (p:ℝ)⁻¹) = if used d n c < p/2 then 1 else 0
  rw [hs]
  by_cases h : used d n c < p/2
  · have hpos : 0 < #(spare d n c) := by
      rw [remaining hd]
      unfold available
      split <;> omega
    have sub : spare d n c ⊆ binSet p R c := filter_subset _ _
    simp only [h, and_true, ite_true]
    rw [sum_ite_mem, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul,
      one_div, mul_inv_cancel₀ (by positivity)]
  · simp [h]

/-- Expected mass after one letter. Invalid starting prefixes already have zero mass. -/
theorem one_letter (hc : p.Coprime R) (d : Path p R) (n : ℕ)
    (w : DigitWord p R m) (hk : k < m) (z : Fin p → Path p R)
    (hz : ∀ a, agree (z a) d n)
    (hx : ∀ a, z a n = digit (shift w k a.val) k) :
    (𝔼 a, mass (z a) (n+1)) =
      if used d n (offset p R (digit w k)) < p/2 then mass d n else 0 := by
  have he (a : Fin p) : mass (z a) (n+1) = mass d n * odds d n (digit (shift w k a.val) k) := by
    rw [next_mass, mass_eq (hz a), hx a, odds_eq (hz a)]
  simp_rw [he]
  rw [← mul_expect]
  by_cases h : legal d n
  · rw [odds_average hc h w hk]
    split <;> simp
  · simp [mass, h]

end Lumen.Adjacent
end
