import MTCount

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Real Lumen.KL Lumen.FirstLevel Lumen.PhaseIntervals
open scoped Classical
variable {n K T i j k r s : ℕ} {q A b E t z : ℝ} {x θ a : ℕ → ℝ} {S : Finset ℕ}

theorem stable (w : Window A b n) (hq : q = 3/2 ∨ q = 2/3)
    (ha : Slopes n a) (hm : Trend n a) (hz : |z| ≤ 1/10)
    (hp : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) (f : ℕ → ℝ)
    (h : ∀ i ∈ range n,
      accept (-z) (a i) (sample q A b i) ≤ f i ∧ f i ≤ accept z (a i) (sample q A b i)) :
    |(∑ i ∈ range n, f i) - ∑ i ∈ range n, rate (a i)| ≤ 50*b/K + 2*z*n := by
  have hl := (abs_le.mp (first_count w hq ha hm (z:=-z) (by rwa [abs_neg]) hp hb)).1
  have hu := (abs_le.mp (first_count w hq ha hm hz hp hb)).2
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hl hu
  exact abs_le.mpr ⟨by linarith only [hl,sum_le_sum fun i hi => (h i hi).1],
    by linarith only [hu,sum_le_sum fun i hi => (h i hi).2]⟩

theorem unshifted (w : Window A b n) (hq : q = 3/2 ∨ q = 2/3)
    (ha : Slopes n a) (hm : Trend n a)
    (hp : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) :
    |(∑ i ∈ range n, if Int.fract (sample q A b i) ≤ 1 - a i * depth (a i) ∨
       1 - a i * (1 - depth (a i)) ≤ Int.fract (sample q A b i) then (1:ℝ) else 0)
      - ∑ i ∈ range n, (2/5 + 19/50 * a i)| ≤ 50*b/K := by
  simpa only [accept,left,right,rate,add_zero,sub_zero,mul_zero] using
    first_count w hq ha hm (z:=0) (by norm_num) hp hb

end Lumen.Moving
end
