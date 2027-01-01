import MTBands
import MTCuts

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Real Lumen.KL Lumen.FirstLevel Lumen.PhaseIntervals
open scoped Classical
variable {n K T i j k r s : ℕ} {q A b E t z : ℝ} {x θ a : ℕ → ℝ} {S : Finset ℕ}

theorem band_error (H : Fixed n x E) (ht : Trend n θ) (c : Bool)
    (hb : ∀ i ∈ range n, 0 ≤ θ i ∧ θ i ≤ 1)
    (hp : 0 < K) (hk : k ∈ range (K+1)) :
    let F := (range n).filter (fun i => bin K (θ i) = k)
    |∑ i ∈ F, (cut c (θ i) (x i) - θ i)| ≤ E + ∑ _i ∈ F, (1:ℝ)/K := by
  intro F
  obtain ⟨u,v,hu,hv,hf⟩ := consecutive ht K k
  let p := (k:ℝ)/K
  let r := min 1 (p+1/K)
  have h0 : 0 ≤ p := by unfold p; positivity
  have h1 : p ≤ 1 := (div_le_one (by positivity : 0 < (K:ℝ))).mpr
    (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk))
  have hr : r ≤ 1 := min_le_left _ _
  have hr' : r ≤ p + 1/K := min_le_right _ _
  have ctrl (t : ℝ) (l : 0 ≤ t) (h : t ≤ 1) :
      |∑ i ∈ F, (cut c t (x i)-t)| ≤ E := by
    unfold F
    rw [hf]
    exact H u v hu hv c t l h
  have hs (i : ℕ) (hi : i ∈ F) : p ≤ θ i ∧ θ i ≤ r := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact sandwich hp (hb i hi).1 (hb i hi).2 he
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [neg_add,← sub_eq_add_neg]
    refine (sub_le_sub (abs_le.mp (ctrl p h0 h1)).1 le_rfl).trans ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu'⟩ := hs i hi
    linarith only [hu',hr',increasing c hl (x i)]
  refine le_trans ?_ (add_le_add (abs_le.mp (ctrl r (le_min zero_le_one (by positivity)) hr)).2 le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hu'⟩ := hs i hi
  linarith only [hl,hr',increasing c hu' (x i)]

theorem moving (H : Fixed n x E) (ht : Trend n θ) (c : Bool)
    (hb : ∀ i ∈ range n, 0 ≤ θ i ∧ θ i ≤ 1) (hp : 0 < K) :
    |∑ i ∈ range n, (cut c (θ i) (x i) - θ i)| ≤
      ((K:ℝ)+1)*E + n*(1/(K:ℝ)) := by
  have hf : ∀ i ∈ range n, bin K (θ i) ∈ range (K+1) :=
    fun i hi => bin_range (hb i hi).2 K
  rw [← sum_fiberwise_of_maps_to hf]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun _ hk => band_error H ht c hb hp hk)).trans_eq ?_)
  rw [sum_add_distrib,sum_fiberwise_of_maps_to hf,sum_const,sum_const,
      card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Lumen.Moving
end
