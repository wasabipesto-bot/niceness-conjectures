import MTBound
import MTTest

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Moving
open Finset Real Lumen.KL Lumen.FirstLevel Lumen.PhaseIntervals
open scoped Classical
variable {n K T i j k r s : ℕ} {q A b E t z : ℝ} {x θ a : ℕ → ℝ} {S : Finset ℕ}

theorem two_cuts (H : Fixed n x E) (ha : Slopes n a) (hm : Trend n a)
    (hz : |z| ≤ 1/10) (hp : 0 < K) :
    |(∑ i ∈ range n, accept z (a i) (x i)) - ∑ i ∈ range n, (rate (a i)+2*z)| ≤
      2*(((K:ℝ)+1)*E + n*(1/(K:ℝ))) := by
  obtain ⟨hl,hr⟩ := shifted_trend ha hm z
  have hs := fun i hi => separated (ha i hi) hz
  have fl := moving H hl true (fun i hi =>
    ⟨(hs i hi).1,(hs i hi).2.1.le.trans (hs i hi).2.2⟩) hp
  have fr := moving H hr false (fun i hi =>
    ⟨(hs i hi).1.trans (hs i hi).2.1.le,(hs i hi).2.2⟩) hp
  rw [← sum_sub_distrib,sum_congr rfl (fun i hi => split_test (ha i hi) hz (x i)),
    sum_sub_distrib,two_mul]
  exact (abs_sub _ _).trans (add_le_add fl fr)

theorem first_count (w : Window A b n) (hq : q = 3/2 ∨ q = 2/3)
    (ha : Slopes n a) (hm : Trend n a) (hz : |z| ≤ 1/10)
    (hp : 0 < K) (hb : (700*((K:ℝ)^2)^4)^2 ≤ b) :
    |(∑ i ∈ range n, accept z (a i) (sample q A b i)) - ∑ i ∈ range n, (rate (a i)+2*z)| ≤
      50*b/K := by
  have hT := pow_pos hp 2
  have hsize : (700*((↑(K^2):ℝ))^4)^2 ≤ b := by simpa only [Nat.cast_pow] using hb
  have hn := population w (large_scale hT hsize).1
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hp
  have hb' := zero_lt_one.trans_le w.size
  refine (two_cuts (fixed_grid w hq hT hsize) ha hm hz hp).trans ?_
  rw [Nat.cast_pow]
  calc
    _ ≤ 2*((2*(K:ℝ))*(12*b/(K:ℝ)^2) + b*(1/(K:ℝ))) := by
      have he : (K:ℝ)+1 ≤ 2*(K:ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
        (mul_le_mul_of_nonneg_right hn (by positivity))) (by norm_num)
    _ = _ := by field_simp; ring

end Lumen.Moving
end
