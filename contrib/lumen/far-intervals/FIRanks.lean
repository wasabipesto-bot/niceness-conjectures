import FICurvature
import FISplit

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Intervals
open Finset Real Lumen.KL Lumen.NearVertex
open scoped BigOperators Classical
variable {i j m : ℕ} {u v : ℤ} {R N ξ w K : ℝ}

variable {n : ℕ}

theorem ranked_interval (s : Scales m R N w K) (hk : Shell K u v) (hv : Vertex u v)
    (hi : i ∈ range m) (hn : n ∈ range m)
    (hd : ∀ t ∈ Set.Ico (start w i) (start w i+w), ((n:ℝ)+1)*w ≤ |t-center u v|)
    (ξ : ℝ) :
    energy R N ξ w u v i ≤ 8112/(w^2*R*K) * reciprocal n := by
  have hp := s.hk
  have hw := s.hw
  have hr := s.hr
  have hb : ((n:ℝ)+1)*w ≤ 1 := by
    have ha : (n:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hn
    linarith only [s.hm,mul_le_mul_of_nonneg_right ha hw.le]
  have hl (t : ℝ) (ht : t ∈ Set.Ico (start w i) (start w i+w)) :
      K*(((n:ℝ)+1)*w) ≤ |bend u v t| := by
    rw [bend_abs hv.1 u t]
    exact mul_le_mul (by linarith only [hp,(shell_bounds hv.1 hk hv.2).1])
      (hd t ht) (by positivity) (by positivity)
  have he := interval_square s hk hi (by positivity : 0 < K*(((n:ℝ)+1)*w))
    (mul_le_of_le_one_right hp.le hb) hl ξ
  refine (mul_le_mul (weight_bound s.hn hw s.hm s.hnw ξ i) he
    (sq_nonneg _) (by positivity)).trans ?_
  unfold reciprocal
  field_simp
  norm_num

theorem side (s : Scales m R N w K) (hk : Shell K u v) (hv : Vertex u v)
    (a : Finset ℕ) (ha : a ⊆ range m) (f : ℕ → ℕ) (hf : Set.InjOn f a)
    (hn : ∀ i ∈ a, f i < m)
    (hd : ∀ i ∈ a, ∀ t ∈ Set.Ico (start w i) (start w i+w), ((f i:ℝ)+1)*w ≤ |t-center u v|)
    (ξ : ℝ) :
    ∑ i ∈ a, energy R N ξ w u v i ≤ 8112/(w^2*R*K)*harmonic m := by
  rw [harmonic,mul_sum]
  apply sum_le_sum_of_injOn f hf
  · intro n hn'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn'
    exact mem_range.mpr (hn i hi)
  · exact fun i hi => ranked_interval s hk hv (ha hi) (mem_range.mpr (hn i hi)) (hd i hi) ξ
  · intro n _ _
    have hr := s.hr
    have hw := s.hw
    have hp := s.hk
    unfold reciprocal
    positivity

theorem left_bound (s : Scales m R N w K) (hk : Shell K u v) (hv : Vertex u v) (ξ : ℝ) :
    ∑ i ∈ leftSet m w (center u v), energy R N ξ w u v i ≤
      8112/(w^2*R*K)*harmonic m := by
  let a := leftSet m w (center u v)
  have ha : a ⊆ range m := filter_subset _ _
  have hr := s.hr
  have hp := s.hk
  have hw := s.hw
  by_cases h : a.Nonempty
  · let r := a.max' h
    have h1 : r ∈ a := max'_mem _ _
    have h2 := mem_range.mp (ha h1)
    have h3 : ∀ i ∈ a, i ≤ r := fun i hi => le_max' _ i hi
    refine side s hk hv a ha (fun i => r-i) ?_ ?_ ?_ ξ
    rotate_left 2
    · intro i hi t ht
      have hx : start w r+2*w ≤ center u v := (mem_filter.mp h1).2
      have ht' := ht.2
      rw [Nat.cast_sub (h3 i hi)]
      unfold start at hx ht'
      exact le_trans (by linarith only [hx,ht']) (neg_le_abs _)
    · intro i hi j hj he
      have hi' := h3 i hi
      have hj' := h3 j hj
      change r-i = r-j at he
      omega
    · intro i _
      exact lt_of_le_of_lt (Nat.sub_le _ _) h2
  change ∑ i ∈ a, energy R N ξ w u v i ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact mul_nonneg (by positivity) (harmonic_nonneg m)

theorem right_bound (s : Scales m R N w K) (hk : Shell K u v) (hv : Vertex u v) (ξ : ℝ) :
    ∑ i ∈ rightSet m w (center u v), energy R N ξ w u v i ≤
      8112/(w^2*R*K)*harmonic m := by
  let a := rightSet m w (center u v)
  have ha : a ⊆ range m := filter_subset _ _
  have hr := s.hr
  have hp := s.hk
  have hw := s.hw
  by_cases h : a.Nonempty
  · let l := a.min' h
    have h1 : l ∈ a := min'_mem _ _
    have h3 : ∀ i ∈ a, l ≤ i := fun i hi => min'_le _ i hi
    refine side s hk hv a ha (fun i => i-l) ?_ ?_ ?_ ξ
    rotate_left 2
    · intro i hi t ht
      have hx : center u v+w ≤ start w l := (mem_filter.mp h1).2
      have ht' := ht.1
      rw [Nat.cast_sub (h3 i hi)]
      unfold start at hx ht'
      exact le_trans (by linarith only [hx,ht']) (le_abs_self _)
    · intro i hi j hj he
      have hi' := h3 i hi
      have hj' := h3 j hj
      change i-l = j-l at he
      omega
    · intro i hi
      exact lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (ha hi))
  change ∑ i ∈ a, energy R N ξ w u v i ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact mul_nonneg (by positivity) (harmonic_nonneg m)

end Lumen.Intervals
end
