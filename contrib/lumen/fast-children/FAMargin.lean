import FAAllowed

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.FastChildren
open Lumen.SlowChildren
open Real Finset Lumen.Moving Lumen.CurvedUnits Lumen.PhaseIntervals
open scoped Classical
variable {a q A B x y z m d h ε : ℝ} {b n i j r u v T : ℕ} {w : ℕ → ℝ}

theorem cancellation (hp : 0 < a) (x : ℝ) :
    rate a*(x*depth a-2-3/10*x) - rate a/a*(3/10*x) = rate a*x/100 - 2*rate a := by
  rw [depth]
  field_simp
  ring

theorem surplus {f s U D : ℝ} (ht : 60000 ≤ T) (hb : (32*T^4)^5 ≤ b)
    (ha : a ∈ Set.Icc (2/3:ℝ) 1) (hu : (b:ℝ)*depth a - 2 ≤ U) (hd : D ≤ 3/10*(b:ℝ))
    (hf : rate a*(U-D)-12*b/(T:ℝ)-64 ≤ f)
    (hs : s ≤ rate a/a*D + 12*b/(T:ℝ) + 128/5) :
    6/1000*(b:ℝ) ≤ f-s := by
  have hb' : 1000000 ≤ b := calc
    1000000 ≤ (32*1^4)^5 := by norm_num
    _ ≤ (32*T^4)^5 := by gcongr; omega
    _ ≤ b := hb
  have hB : 1000000 ≤ (b:ℝ) := by exact_mod_cast hb'
  have hT : 60000 ≤ (T:ℝ) := by exact_mod_cast ht
  have he : 12*b/(T:ℝ) ≤ b/5000 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α:=ℝ) b)]
  have hp : 0 < a := by linarith only [ha.1]
  have hr : 0 < rate a := by unfold rate; positivity
  have hl : 49/75 ≤ rate a := by rw [rate]; linarith only [ha.1]
  have hr' : rate a ≤ 1 := by rw [rate]; linarith only [ha.2]
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub hu hd) hr.le
  have h2 := mul_le_mul_of_nonneg_left hd (div_nonneg hr.le hp.le)
  have h3 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) b)
  linarith only [hf,hs,h1,h2,h3,cancellation hp b,he,hB,hr']

end Lumen.FastChildren
end
