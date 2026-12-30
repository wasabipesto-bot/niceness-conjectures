import EarlyWeight

/- Contributor: Lumen, model GPT-6 -/
noncomputable section
namespace Lumen.Initial
open Finset Lumen.Law Lumen.Family Lumen.Moving Lumen.Average Lumen.Delayed
open Lumen.Indexed (discrepancy family Extras)
open Real (exp log)
open scoped BigOperators Classical

variable {p R i j n s a₀ d m : ℕ} [NeZero p] [NeZero R]
variable {t K M U : ℝ}

/-- Enough upper room to include the first integral depth with Family.Depth. -/
def Short (p d : ℕ) := (d:ℝ) ≤ 2*exp (2*log p/5)

def firstDepth (p : ℕ) := ⌈exp (2*log p/5)⌉₊

theorem first (p : ℕ) [NeZero p] : Depth p (firstDepth p) ∧ Short p (firstDepth p) := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have h₁ := Real.log_nonneg h
  have h₂ := Real.one_le_exp (by positivity : 0 ≤ 2*log p/5)
  unfold firstDepth Short Depth
  refine ⟨Nat.le_ceil _,?_⟩
  linarith only [Nat.ceil_lt_add_one (Real.exp_pos (2*log p/5)).le,h₂]

theorem scale (hl : 160 ≤ log p) (hd : Short p d) :
    4*d ≤ p ∧ 8*(d:ℝ)^2/p ≤ 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have he : 32 ≤ exp (log p/5) := by linarith [Real.add_one_le_exp (log p/5)]
  have hx := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) d) hd 2
  have hb : 8*(d:ℝ)^2 ≤ p := by
    calc
      _ ≤ 32*(exp (2*log p/5))^2 := by linarith only [hx]
      _ ≤ exp (log p/5)*(exp (2*log p/5))^2 :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = p := by rw [sq,← Real.exp_add,← Real.exp_add,
        show log p/5+(2*log p/5+2*log p/5) = log p by ring,Real.exp_log hp]
  have hb' : 8*d^2 ≤ p := by exact_mod_cast hb
  exact ⟨by nlinarith, (div_le_one hp).mpr hb⟩

theorem scale_dev (hd : Short p d) (hk : 0 ≤ K) (hk' : K ≤ log p/100)
    (ht : |t| ≤ exp (26*log p/100)) :
    |t| *(2*d*(K/p)) ≤ 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  have hm := mul_le_mul ht hd (Nat.cast_nonneg _) (Real.exp_pos _).le
  have he : 4*K ≤ exp (34*log p/100) := by
    linarith [Real.add_one_le_exp (34*log p/100)]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_one hp]
  calc
    _ ≤ exp (26*log p/100)*exp (2*log p/5)*(4*K) := by
      linarith only [mul_le_mul_of_nonneg_right hm hk]
    _ ≤ exp (26*log p/100)*exp (2*log p/5)*exp (34*log p/100) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = p := by
      rw [← Real.exp_add,← Real.exp_add,
        show 26*log p/100+2*log p/5+34*log p/100 = log p by ring, Real.exp_log hp]

end Lumen.Initial
end
