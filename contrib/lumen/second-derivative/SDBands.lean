import SDSpacing

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Second
open Finset Real Lumen.KL
open scoped BigOperators Classical
variable {n i j : ℕ} {μ δ V : ℝ} {d f : ℕ → ℝ} {s : Finset ℕ}

theorem middle {a : ℤ} (hp : 0 < μ) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hg : Gaps n μ (inc f))
    (hs : ∀ j, j ∈ s ↔ j < n ∧ (a:ℝ)+δ ≤ inc f j ∧ inc f j ≤ a+1-δ) :
    ‖∑ j ∈ s, wave (f j)‖ ≤ 1/δ := by
  rcases s.eq_empty_or_nonempty with rfl | he
  · simp only [sum_empty,norm_zero]
    positivity
  let l := s.min' he
  let r := s.max' he
  have hl := (hs l).mp (min'_mem _ _)
  have hr := (hs r).mp (max'_mem _ _)
  have ho := ordered hp hg
  have ht : s = Icc l r := by
    refine Subset.antisymm (hull he) ?_
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hjn := h2.trans_lt hr.1
    refine (hs j).mpr ⟨hjn,?_⟩
    rcases ho with h | h
    · exact ⟨hl.2.1.trans (h l j h1 hjn),(h j r h2 hr.1).trans hr.2.2⟩
    · exact ⟨hr.2.1.trans (neg_le_neg_iff.mp (h j r h2 hr.1)),
        (neg_le_neg_iff.mp (h l j h1 hjn)).trans hl.2.2⟩
  rw [ht,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
  have hrn := hr.1
  have H := first_difference (n:=r+1-l) (a:=a) (f:=fun j => f (l+j)) hd hd'
    (by
      intro j hj
      have hm : l+j ∈ s := by rw [ht,mem_Icc]; omega
      simpa only [inc,Nat.add_assoc] using ((hs _).mp hm).2)
    (by
      rcases ho with h | h
      · left
        intro j hj
        simpa only [inc,Nat.add_assoc] using h (l+j) (l+j+1) (by omega) (by omega)
      · right
        intro j hj
        simpa only [inc,Nat.add_assoc] using
          neg_le_neg_iff.mp (h (l+j) (l+j+1) (by omega) (by omega)))
  refine (H.1.trans H.2).trans ?_
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith only [mul_le_mul_of_nonneg_right Real.two_le_pi hd.le]

def fibre (n : ℕ) (d : ℕ → ℝ) (a : ℤ) := (range n).filter fun j => ⌊d j⌋ = a

theorem band (a : ℤ) (hp : 0 < μ) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hsq : δ^2 = μ) (hg : Gaps n μ (inc f)) :
    ‖∑ j ∈ fibre n (inc f) a, wave (f j)‖ ≤ 4/δ := by
  let b := fibre n (inc f) a
  let p := fun j => inc f j < (a:ℝ)+δ
  let q := fun j => (a:ℝ)+1-δ < inc f j
  let t := b.filter fun j => ¬p j
  have hb (j : ℕ) : j ∈ b ↔ j < n ∧ (a:ℝ) ≤ inc f j ∧ inc f j < a+1 := by
    simp only [b,fibre,mem_filter,mem_range,Int.floor_eq_iff]
  have hl := (simple (b.filter p) f).trans (narrow (x:=(a:ℝ)) hp hd hg (by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    obtain ⟨hn,h3,_⟩ := (hb j).mp h1
    exact ⟨hn,h3,le_of_lt h2⟩))
  have hu := (simple (t.filter q) f).trans (narrow (x:=(a:ℝ)+1-δ) hp hd hg (by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    obtain ⟨hn,_,h3⟩ := (hb j).mp (mem_filter.mp h1).1
    exact ⟨hn,le_of_lt h2,by rw [sub_add_cancel]; exact h3.le⟩))
  have hm := middle (a:=a) (s:=t.filter fun j => ¬q j) hp hd hd' hg (by
    intro j
    simp only [t,mem_filter,hb,p,q,not_lt]
    exact ⟨fun h => ⟨h.1.1.1,h.1.2,h.2⟩,fun h =>
      ⟨⟨⟨h.1,by linarith only [hd,h.2.1],by linarith only [hd,h.2.2]⟩,h.2.1⟩,h.2.2⟩⟩)
  rw [← sum_filter_add_sum_filter_not b p,← sum_filter_add_sum_filter_not t q]
  refine (norm_add_le _ _).trans ((add_le_add hl
    ((norm_add_le _ _).trans (add_le_add hu hm))).trans ?_)
  rw [← hsq]
  field_simp
  linarith

end Lumen.Second
end
