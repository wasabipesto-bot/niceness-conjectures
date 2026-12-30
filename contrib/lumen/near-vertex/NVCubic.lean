import NVCentral
import NVOuter

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

/-- Applies regardless of resonance. The central band includes both
endpoints. No assumption on the size of N*a is needed. -/
theorem cubic (hr : 0 < R) (hn : 0 < N) (hk : 0 < K) (ha : 0 < a)
    (hv : v ≠ 0) (hl : K ≤ 3*|(v:ℝ)|) (hu : |(v:ℝ)| ≤ 2*K)
    (he : R*K*a^3 = 1) (hd : 96*(R/N)*K*w^2 ≤ 1)
    (hs : Consecutive s) (hc : Close s ξ N w u v) :
    ‖∑ j ∈ s, term R N ξ u v j‖ ≤ 1+28*N*a := by
  rcases le_total (N*a) 2 with hm | hm
  · have h := short_radius hn ha he hd hm
    refine (central hn ha (fun j hj => (hc j hj).trans h) R).trans ?_
    linarith only [mul_pos hn ha]
  let p := fun j => sample ξ N j < center u v - a
  let q := fun j => center u v + a < sample ξ N j
  let t := s.filter fun j => ¬p j
  have hmono := sample_mono hn ξ
  have hleft : Consecutive (s.filter p) :=
    cut hs (fun _ _ _ hk _ _ hjk => lt_of_le_of_lt (hmono hjk) hk)
  have ht : Consecutive t :=
    cut hs (fun _ _ hi _ _ hij _ hj => hi (lt_of_le_of_lt (hmono hij) hj))
  have hright : Consecutive (t.filter q) :=
    cut ht (fun _ _ hi _ _ hij _ => lt_of_lt_of_le hi (hmono hij))
  have h1 := outer hr hn hk ha hv hl hu he hm hd hleft
    (fun j hj => hc j (mem_filter.mp hj).1)
    (Or.inl (fun _ hj => le_of_lt (mem_filter.mp hj).2))
  have h2 := outer hr hn hk ha hv hl hu he hm hd hright
    (fun j hj => hc j (mem_filter.mp (mem_filter.mp hj).1).1)
    (Or.inr (fun _ hj => le_of_lt (mem_filter.mp hj).2))
  have h3 := central (u:=u) (v:=v) (ξ:=ξ) (s:=t.filter fun j => ¬q j) hn ha
    (by
      intro j hj
      simp only [t,p,q,mem_filter,not_lt] at hj
      rw [abs_le]
      constructor <;> linarith only [hj.1.2,hj.2]) R
  rw [← sum_filter_add_sum_filter_not s p,← sum_filter_add_sum_filter_not t q]
  refine (norm_add_le _ _).trans ((add_le_add h1
    ((norm_add_le _ _).trans (add_le_add h2 h3))).trans ?_)
  exact le_of_eq (by ring)

end Lumen.NearVertex
end
