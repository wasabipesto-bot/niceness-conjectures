import PSCells

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ProductTest
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips Lumen.PolyTest Lumen.Smoothing
open scoped BigOperators Classical
variable {q D B b i d : ℕ} {x y ρ N ξ c γ : ℝ} {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ}

def distant (q D : ℕ) (x ρ : ℝ) (j : ℕ) :=
  if Far ρ (x-(j:ℝ)/q) then weight q D x j else 0

theorem distant_le (hd : 0 < D) (hq : D ≤ q) (hr : 0 < ρ) (x : ℝ) :
    ∑ j ∈ range q, distant q D x ρ j ≤ 8/(D*ρ) := by
  simpa only [outside,sum_filter,distant] using tail hd hq hr x

theorem four (hf : Small f) (z w : ℝ × ℝ) : ‖f z-f w‖ ≤ 4 :=
  (norm_sub_le _ _).trans ((add_le_add (hf z) (hf w)).trans_eq (by norm_num))

theorem cost (hb : 0 < B) (hf : Small f) (ht : Flat B f) (hz : InSquare z)
    (hx : ¬ closeTo B ρ z.1) (hy : ¬ closeTo B ρ z.2) {j : ℕ × ℕ}
    (hj : j ∈ nodes q) (D : ℕ) :
    ‖(tensor q D z j:ℂ)*(f (point q j)-f z)‖ ≤
      (distant q D z.1 ρ j.1 * weight q D z.2 j.2 +
       weight q D z.1 j.1 * distant q D z.2 ρ j.2) * 4 := by
  rw [term_norm,abs_of_nonneg (positive _ _ _ _)]
  have he := mul_le_mul_of_nonneg_left (four hf (point q j) z) (positive q D z j)
  have hp (x : ℝ) (k : ℕ) : 0 ≤ distant q D x ρ k := by
    unfold distant
    split
    · exact nonnegative _ _ _ _
    · exact le_rfl
  by_cases h1 : Far ρ (z.1-(j.1:ℝ)/q)
  · have hx' : distant q D z.1 ρ j.1 = weight q D z.1 j.1 := ite_eq_left h1
    rw [hx']
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (nonnegative _ _ _ _) (hp _ _))) (by norm_num))
  by_cases h2 : Far ρ (z.2-(j.2:ℝ)/q)
  · have hy' : distant q D z.2 ρ j.2 = weight q D z.2 j.2 := ite_eq_left h2
    rw [hy']
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (mul_nonneg (hp _ _) (nonnegative _ _ _ _))) (by norm_num))
  have hu := node_in hj
  have hv := ht z (point q j) hz hu (same_floor hb hz.1 hu.1 hx h1)
    (same_floor hb hz.2 hu.2 hy h2)
  rw [hv,sub_self,norm_zero,mul_zero]
  exact mul_nonneg (add_nonneg (mul_nonneg (hp _ _) (nonnegative _ _ _ _))
    (mul_nonneg (nonnegative _ _ _ _) (hp _ _))) (by norm_num)

theorem local_error (hd : 0 < D) (hq : D ≤ q) (hr : 0 < ρ) (hb : 0 < B)
    (hf : Small f) (ht : Flat B f) (hz : InSquare z)
    (hx : ¬ closeTo B ρ z.1) (hy : ¬ closeTo B ρ z.2) :
    ‖smooth q D f z - f z‖ ≤ 64/(D*ρ) := by
  have h : smooth q D f z - f z =
      ∑ j ∈ nodes q, (tensor q D z j:ℂ)*(f (point q j)-f z) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,← Complex.ofReal_sum,mass hd hq,
      Complex.ofReal_one,one_mul,smooth]
  rw [h]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj =>
    cost hb hf ht hz hx hy hj D).trans ?_)
  rw [← sum_mul,sum_add_distrib,split_sum q (distant q D z.1 ρ) (weight q D z.2),
    split_sum q (weight q D z.1) (distant q D z.2 ρ),mass_one hd hq,mass_one hd hq,
    mul_one,one_mul]
  exact (mul_le_mul_of_nonneg_right
    (add_le_add (distant_le hd hq hr z.1) (distant_le hd hq hr z.2))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end Lumen.ProductTest
end
