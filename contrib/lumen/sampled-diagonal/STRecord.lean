import STScale

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Sampled
open Finset Real Lumen.ShellEnergy Lumen.PolyTest Lumen.ProductTest Lumen.Saving
open Lumen.NearVertex Lumen.Intervals Lumen.Translate
open scoped BigOperators Classical ComplexConjugate
variable {D H b i d M : ℕ} {R w β t u N ξ c γ : ℝ} {a : Freq → ℂ} {F : ℝ × ℝ → ℂ}

def realAvg (N ξ : ℝ) (f : ℝ → ℝ) :=
  (∑ j ∈ window ξ N (1/2) (1/4), f (sample ξ N j)) / (#(window ξ N (1/2) (1/4)):ℝ)

def response (H : ℕ) (N ξ β : ℝ) (k : Freq) :=
  realAvg N ξ fun t => ‖pulse H β t k‖^2

def spectrum (D H : ℕ) (N ξ β : ℝ) (a : Freq → ℂ) :=
  ∑ k ∈ box (D+1), ‖a k‖^2 * response H N ξ β k

theorem cast_avg (N ξ : ℝ) (f : ℝ → ℝ) :
    empirical N ξ (fun t => (f t:ℂ)) = (realAvg N ξ f:ℂ) := by
  rw [realAvg,empirical,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]

theorem swap (D H : ℕ) (N ξ β : ℝ) (a : Freq → ℂ) :
    empirical N ξ (atMean D H β a) = (spectrum D H N ξ β a:ℂ) := by
  unfold atMean
  rw [cast_avg]
  congr 1
  unfold realAvg diagonal spectrum response
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,realAvg,mul_assoc,← div_eq_mul_inv]

theorem on_sample (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hH : 0 < H) (h : H*|β| ≤ (b:ℝ)^(-(γ*i)))
    (hs : Small (poly (cutoff b i c γ) a))
    (hf : Regular (cutoff b i c γ) (poly (cutoff b i c γ) a)) (ξ : ℝ) :
    let D := cutoff b i c γ
    let R := level b i c
    |realAvg N ξ (fun t => ‖meanShift H β (poly D a) t (torus (curve R t))‖^2) -
      spectrum D H N ξ β a| ≤ (1024*π+4)*(b:ℝ)^(-3*γ*i) := by
  have hg := record_grid hb hc hγ hgap hi hid hN
  have he := frozen hb hc hγ hgap hi hid hdb hN hH hs β ξ (start (width (cells b i c γ)))
  have hm := (both hg hH hs hf he).trans (total_cost hb hc hγ hgap hi h)
  unfold atCurve powerTest at hm
  rw [cast_avg,swap,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hm
  exact hm

theorem response_le (hH : 0 < H) (N ξ β : ℝ) (k : Freq) : response H N ξ β k ≤ 1 := by
  let W := window ξ N (1/2) (1/4)
  unfold response realAvg
  rcases W.eq_empty_or_nonempty with he|hne
  · change (∑ j ∈ W, ‖pulse H β (sample ξ N j) k‖^2) / (#W:ℝ) ≤ 1
    simp [he]
  have hp : (0:ℝ) < #W := Nat.cast_pos.mpr (card_pos.mpr hne)
  rw [div_le_iff₀ hp,one_mul]
  calc
    _ ≤ ∑ _j ∈ W, (1:ℝ)^2 :=
      sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (pulse_bound hH β _ k) _
    _ = _ := by simp

theorem bounded_test (N ξ : ℝ) (G V : ℝ → ℂ)
    (hG : ∀ j ∈ window ξ N (1/2) (1/4), ‖G (sample ξ N j)‖ ≤ 1) :
    ‖empirical N ξ (fun t => G t * V t)‖^2 ≤ realAvg N ξ (fun t => ‖V t‖^2) := by
  let W := window ξ N (1/2) (1/4)
  let z (j : ℤ) := G (sample ξ N j) * V (sample ξ N j)
  change ‖(∑ j ∈ W, z j) / (#W:ℂ)‖^2 ≤ (∑ j ∈ W, ‖V (sample ξ N j)‖^2) / (#W:ℝ)
  rcases W.eq_empty_or_nonempty with he|hne
  · simp [he]
  have hp := card_pos.mpr hne
  have he := weighted_cs W (fun _ => (#W:ℝ)⁻¹) z (fun _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)])
  rw [← mul_sum,← mul_sum,Complex.ofReal_inv,Complex.ofReal_natCast,
    ← div_eq_inv_mul,← div_eq_inv_mul] at he
  refine he.trans (div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity))
  unfold z
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hG j hj)) _

theorem reduction (hb : 2 ≤ b) (hc : 0 < c) (hγ : 0 < γ)
    (hgap : 100*γ < min c (1-4*c)) (hi : ⌈(100:ℝ)/γ⌉₊ ≤ i)
    (hid : i ≤ d) (hdb : d ≤ b/10) (hN : (b:ℝ)^((1-c+6*γ)*d) ≤ N)
    (hH : 0 < H) (h : H*|β| ≤ (b:ℝ)^(-(γ*i)))
    (hs : Small (poly (cutoff b i c γ) a))
    (hf : Regular (cutoff b i c γ) (poly (cutoff b i c γ) a)) (ξ : ℝ)
    (G : ℝ → ℂ) (hG : ∀ j ∈ window ξ N (1/2) (1/4), ‖G (sample ξ N j)‖ ≤ 1) :
    let D := cutoff b i c γ
    let R := level b i c
    ‖empirical N ξ (fun t => G t * meanShift H β (poly D a) t (torus (curve R t)))‖^2 ≤
      spectrum D H N ξ β a + (1024*π+4)*(b:ℝ)^(-3*γ*i) := by
  have he := on_sample hb hc hγ hgap hi hid hdb hN hH h hs hf ξ
  dsimp only at he ⊢
  refine (bounded_test N ξ G _ hG).trans ?_
  linarith only [(abs_le.mp he).2]

end Lumen.Sampled
end
