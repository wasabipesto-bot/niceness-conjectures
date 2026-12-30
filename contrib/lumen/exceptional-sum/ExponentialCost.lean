import MassRecords

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Tail
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Lumen.Adjacent (exceptional originalMass rootPath)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ N d m : ℕ} [NeZero p] [NeZero R]
variable {q t u K M U : ℝ}

theorem cubic {x : ℝ} (h : 10000 ≤ x) :
    3*x^3 ≤ exp (x/4) / 10 := by
  have hx : 0 ≤ x := by linarith
  have hh : (96000000:ℝ) ≤ x^2 := by nlinarith
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ x/20)
    (show x/20 ≤ exp (x/20) by linarith [Real.add_one_le_exp (x/20)]) 5
  rw [← Real.exp_nat_mul, show (↑(5:ℕ):ℝ)*(x/20) = x/4 by norm_num; ring] at he
  linarith only [he, mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ x^3)]

omit [NeZero p] [NeZero R] in
theorem three {x y z X : ℝ} (hx' : x ≤ exp (X^3))
    (hy : y ≤ X^3) (hz : 0 < z) (hz' : z ≤ exp (X^3)) (hX : 10000 ≤ X) :
    x*exp y / exp (exp (X/4)/10) ≤ 1/z := by
  rw [div_le_div_iff₀ (Real.exp_pos _) hz, one_mul]
  have h := mul_le_mul (mul_le_mul hx' (Real.exp_le_exp.mpr hy) (Real.exp_pos _).le
    (Real.exp_pos _).le) hz' hz.le (by positivity)
  rw [← Real.exp_add,← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  linarith only [cubic hX]

omit [NeZero p] [NeZero R] in
theorem room {a H : ℕ} (hH : 1 ≤ H) (h : Ready p H ((a+1)*(n+46))) :
    10000 ≤ log p ∧ (↑((a+1)*(n+46)):ℝ) ≤ log p := by
  have hL : (1:ℝ) ≤ ↑((a+1)*(n+46)) := by
    exact_mod_cast (show 1 ≤ (a+1)*(n+46) by nlinarith)
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  unfold Ready at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hH'
    (Nat.cast_nonneg (α:=ℝ) ((a+1)*(n+46)))]

theorem rate_cost {a : ℕ} (hp : 5 ≤ p) (hr : R ≤ p^a)
    (hs : 8*s ≤ p*R) (hk : 0 ≤ K) (hk' : K ≤ log p / 100)
    (hl : 10000 ≤ log p) (hb : (↑((a+1)*(n+46)):ℝ) ≤ log p) :
    (s:ℝ)*rate p R n s K ≤ (log p)^3 := by
  have h₀ : 0 ≤ log p := by linarith
  refine (Delayed.exponent hp hr hs le_rfl hk).trans ?_
  have hy : (↑((a+1)*(n+46)):ℝ) * log p + 2 ≤ 2*(log p)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb h₀]
  refine (mul_le_mul (by linarith : K/8 ≤ log p / 2) hy (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

omit [NeZero R] in
theorem size_cost {a : ℕ} (hr : R ≤ p^a) (hl : 10000 ≤ log p)
    (hb : (↑((a+1)*(n+46)):ℝ) ≤ log p) :
    (p:ℝ)*(p*R) ≤ exp ((log p)^3) := by
  have hp := NeZero.pos p
  have ha : (↑(a+2):ℝ) ≤ log p :=
    le_trans (by exact_mod_cast (show a+2 ≤ (a+1)*(n+46) by nlinarith)) hb
  have hz : p*(p*R) ≤ p^(a+2) := by
    rw [pow_succ',pow_succ']
    exact Nat.mul_le_mul_left p (Nat.mul_le_mul_left p hr)
  refine le_trans (by exact_mod_cast hz : (p:ℝ)*(p*R) ≤ (p:ℝ)^(a+2)) ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  have h₀ : 0 ≤ log p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ log p by linarith)
    (sq_nonneg (log p))
  linarith only [mul_le_mul_of_nonneg_right ha h₀,h₁]

end Lumen.Tail
end
