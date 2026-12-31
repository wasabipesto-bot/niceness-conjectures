import PSWeights

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ProductTest
open Finset Real Lumen.NearVertex Lumen.Saving Lumen.Strips Lumen.PolyTest Lumen.Smoothing
open scoped BigOperators Classical
variable {q D B b i d : ℕ} {x y ρ N ξ c γ : ℝ} {z : ℝ × ℝ} {f : ℝ × ℝ → ℂ}

theorem product_diff {a b u v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    |a*u-b*v| ≤ a*|u-v| + |a-b| * v := by
  have h := abs_add_le (a*(u-v)) ((a-b)*v)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hv] at h
  exact le_trans (le_of_eq (congrArg abs (by ring))) h

theorem tensor_change (hd : 0 < D) (hq : D ≤ q) (z w : ℝ × ℝ) :
    ∑ j ∈ nodes q, |tensor q D z j-tensor q D w j| ≤
      4*π*D*(|z.1-w.1|+|z.2-w.2|) := by
  let a := weight q D z.1
  let u := weight q D z.2
  let b := weight q D w.1
  let v := weight q D w.2
  calc
    _ ≤ ∑ j ∈ nodes q, (a j.1*|u j.2-v j.2| + |a j.1-b j.1| * v j.2) :=
      sum_le_sum fun j _ => product_diff (nonnegative _ _ _ _) (nonnegative _ _ _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,split_sum q a (fun k => |u k-v k|),
        split_sum q (fun k => |a k-b k|) v,mass_one hd hq z.1,mass_one hd hq w.2,
        one_mul,mul_one,mul_add,add_comm]
      exact add_le_add (translation hd hq _ _) (translation hd hq _ _)

theorem lipschitz (hd : 0 < D) (hq : D ≤ q) (hf : Small f) (z w : ℝ × ℝ) :
    ‖smooth q D f z - smooth q D f w‖ ≤ 8*π*D*(|z.1-w.1|+|z.2-w.2|) := by
  unfold smooth
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul,← Complex.ofReal_sub]
  refine (weighted (a:=fun j => tensor q D z j - tensor q D w j) hf q).trans ?_
  exact (mul_le_mul_of_nonneg_right (tensor_change hd hq z w) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Lumen.ProductTest
end
