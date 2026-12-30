import NVGeometry
import SDGrid

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

theorem outer (hr : 0 < R) (hn : 0 < N) (hk : 0 < K) (ha : 0 < a)
    (hv : v ≠ 0) (hl : K ≤ 3*|(v:ℝ)|) (hu : |(v:ℝ)| ≤ 2*K)
    (he : R*K*a^3 = 1) (hm : 2 ≤ N*a) (hd : 96*(R/N)*K*w^2 ≤ 1)
    (hs : Consecutive s) (hc : Close s ξ N w u v)
    (hp : (∀ j ∈ s, sample ξ N j ≤ center u v - a) ∨
      (∀ j ∈ s, center u v + a ≤ sample ξ N j)) :
    ‖∑ j ∈ s, term R N ξ u v j‖ ≤ 13*N*a := by
  rcases s.eq_empty_or_nonempty with rfl | hx
  · rw [sum_empty,norm_zero]
    positivity
  obtain ⟨l,h1,r,h2,n,hspan,hgap,ht⟩ := translate hs hx R N ξ u v
  have hwidth : ((n-1:ℕ):ℝ)/N ≤ 4*w := by
    rw [hgap]
    linarith only [(abs_le.mp (hc l h1)).1,(abs_le.mp (hc r h2)).2]
  have hlow (t : ℝ) (ht : t ∈ spanGrid l ξ N n) : K*a ≤ |bend u v t| := by
    rw [hspan] at ht
    have h3 : a ≤ |t-center u v| := by
      rcases hp with h | h
      · exact le_trans (by linarith only [ht.2,h r h2]) (neg_le_abs _)
      · exact le_trans (by linarith only [ht.1,h l h1]) (le_abs_self _)
    rw [bend_abs hv]
    exact mul_le_mul (by linarith only [hl,hk]) h3 ha.le (by positivity)
  have hhigh (t : ℝ) (ht : t ∈ spanGrid l ξ N n) : |bend u v t| ≤ 24*K*w := by
    rw [hspan] at ht
    rw [bend_abs hv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6))
      (close_span hc h1 h2 ht) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hsq : R*(K*a) = (1/a)^2 := by
    field_simp
    linarith only [he]
  have hsmall : R*(K*a)/N^2 ≤ 1/4 := by
    rw [hsq]
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num) hm 2]
  have hvar : R/N*(4*w)*(24*K*w) ≤ 1 := by
    linarith only [hd]
  rw [ht]
  refine (Second.grid_sum hr hn (by positivity) hsmall hwidth hvar hlow hhigh).trans ?_
  rw [hsq,Real.sqrt_sq (by positivity),one_div,div_inv_eq_mul]

end Lumen.NearVertex
end
