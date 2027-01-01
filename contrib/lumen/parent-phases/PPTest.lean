import PPStrip

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.ParentPhases
open Finset Real Lumen.KL
open scoped Classical ComplexConjugate
variable {g u v : ℝ → ℝ} {q σ x y A b B h r s t : ℝ} {n : ℕ}

def cost (B h r s : ℝ) := 10*B/(π*(h*(s-r)))

def corr (g : ℝ → ℝ) (b B h r s A : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, wave (phase g b B h s (A+j) - phase g b B h r (A+j))

theorem estimate (w : Span b B h r s A n) (hc : Curved g u v) :
    ‖corr g b B h r s A n‖ ≤ cost B h r s := by
  rcases Nat.eq_zero_or_pos n with h0|hn
  · simp only [corr,h0,range_zero,sum_empty,norm_zero]
    exact div_nonneg (mul_nonneg (by norm_num) w.scale.le)
      (mul_nonneg pi_pos.le (mul_nonneg w.mode.le (sub_nonneg.mpr w.ordered.le)))
  let f := fun t => phase g b B h s t - phase g b B h r t
  let d := fun t => speed u b B h s t - speed u b B h r t
  have hder (t : ℝ) (ht : t ∈ Set.Icc A (point A 1 (n-1))) : HasDerivAt f (d t) t := by
    obtain ⟨hx,hy⟩ := w.inside hn ht
    exact ((along w.scale hc h hy).1.sub (along w.scale hc h hx).1)
  obtain ⟨hp,hq⟩ := w.sep_bounds
  have hs : ∀ t ∈ between A 1 n,
      ((0:ℤ):ℝ) + sep B h r s/5 ≤ 1*d t ∧ 1*d t ≤ (0:ℤ)+1-sep B h r s/5 := by
    intro t ht
    simpa only [d,Int.cast_zero,zero_add,one_mul] using w.strip hn hc ht
  obtain ⟨hl,hu⟩ := first_derivative (by positivity : 0 < sep B h r s/5)
    (by linarith) zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Set.Ioo_subset_Icc_self ht)) hs (Or.inr (w.falls hn hc))
  have hb := w.scale
  have hh := w.mode
  have hr := sub_pos.mpr w.ordered
  have e : 2/(π*(sep B h r s/5)) = cost B h r s := by
    unfold cost sep
    field_simp
    ring
  simpa only [corr,f,point,mul_one] using (hl.trans hu).trans_eq e

theorem reflect (x : ℝ) : conj (wave x) = wave (-x) := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,mul_neg,Complex.ofReal_neg,neg_mul]

theorem corr_product (g : ℝ → ℝ) (b B h r s A : ℝ) (n : ℕ) :
    corr g b B h r s A n =
      ∑ j ∈ range n, wave (phase g b B h s (A+j)) * conj (wave (phase g b B h r (A+j))) := by
  simp only [corr,reflect,← wave_add,sub_eq_add_neg]

theorem reverse_mode (g : ℝ → ℝ) (b B h r s A : ℝ) (n : ℕ) :
    ‖corr g b B (-h) r s A n‖ = ‖corr g b B h r s A n‖ := by
  have he : corr g b B (-h) r s A n = conj (corr g b B h r s A n) := by
    rw [corr,corr,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [reflect]
    congr 1
    unfold phase
    ring
  rw [he,RCLike.norm_conj]

end Lumen.ParentPhases
end
