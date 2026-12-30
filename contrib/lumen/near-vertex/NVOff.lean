import NVGeometry

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.NearVertex
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {s : Finset ℤ} {u v i j k : ℤ} {R N ξ w a K δ : ℝ}

theorem off_side (hr : 0 < R) (hn : 0 < N) (hv : v ≠ 0)
    (hu : |(v:ℝ)| ≤ 2*K) (hd : 0 < δ) (he : 24*(R/N)*K*w^2 ≤ δ)
    (ho : ¬Resonance (R/N) δ u v) (hs : Consecutive s) (hc : Close s ξ N w u v)
    (hp : (∀ j ∈ s, sample ξ N j ≤ center u v) ∨
      (∀ j ∈ s, center u v ≤ sample ξ N j)) :
    ‖∑ j ∈ s, term R N ξ u v j‖ ≤ 2/(π*δ) := by
  rcases s.eq_empty_or_nonempty with rfl | hx
  · rw [sum_empty,norm_zero]
    positivity
  obtain ⟨l,hl,r,hrr,n,hspan,_,ht⟩ := translate hs hx R N ξ u v
  obtain ⟨hd',b,h1,h2⟩ := strip ho
  rw [ht]
  apply shifted_grid (a:=b) hd (by linarith only [hd']) hr.le hn
  · intro t h
    rw [hspan] at h
    have hb := abs_le.mp ((speed_error (div_pos hr hn).le hv hu
      (close_span hc hl hrr h)).trans he)
    unfold speed at hb
    constructor <;> linarith only [hb.1,hb.2,h1,h2]
  · apply bend_sign hv
    rw [hspan]
    rcases hp with h | h
    · exact Or.inl fun _ ht => ht.2.le.trans (h r hrr)
    · exact Or.inr fun _ ht => (h l hl).trans ht.1.le

/-- Split at the vertex. A sample on the vertex belongs to the left. -/
theorem off_resonance (hr : 0 < R) (hn : 0 < N) (hv : v ≠ 0)
    (hu : |(v:ℝ)| ≤ 2*K) (hd : 0 < δ) (he : 24*(R/N)*K*w^2 ≤ δ)
    (ho : ¬Resonance (R/N) δ u v) (hs : Consecutive s) (hc : Close s ξ N w u v) :
    ‖∑ j ∈ s, term R N ξ u v j‖ ≤ 4/(π*δ) := by
  let p := fun j => sample ξ N j ≤ center u v
  have hm := sample_mono hn ξ
  have hl : Consecutive (s.filter p) :=
    cut hs (fun _ _ _ hk _ _ hjk => (hm hjk).trans hk)
  have hrr : Consecutive (s.filter fun j => ¬p j) :=
    cut hs (fun _ _ hi _ _ hij _ hj => hi ((hm hij).trans hj))
  have h1 := off_side hr hn hv hu hd he ho hl
    (fun j hj => hc j (mem_filter.mp hj).1) (Or.inl (fun _ hj => (mem_filter.mp hj).2))
  have h2 := off_side hr hn hv hu hd he ho hrr
    (fun j hj => hc j (mem_filter.mp hj).1)
    (Or.inr (fun _ hj => le_of_not_ge (mem_filter.mp hj).2))
  rw [← sum_filter_add_sum_filter_not s p]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  exact le_of_eq (by ring)

end Lumen.NearVertex
end
