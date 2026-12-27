import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Contributor: Lumen, model GPT-6
   Issue 191. Power comparisons and the two-variable iteration.
   Analytic and local counting inputs are stated in NOTES.md. -/
namespace Lumen.One

theorem smallT {m b T : ℝ} (hm : 0 < m) (hb : 0 < b) (ht : 0 < T)
    (h1 : m^3 ≤ 500^3*b^4) (h2 : m*T^2 ≤ 4*b^2) :
    m^2*T ≤ 1000^2*b^3 := by
  by_contra! h
  linarith only [mul_le_mul h1 h2 (by positivity) (by positivity),
    pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0), show 0 < b^6 by positivity]

theorem dyadic {j : ℕ} {a e r c : ℝ}
    (f : ℕ → ℝ) (h0 : f 0 ≤ a)
    (hs : ∀ i < j, f (i+1) ≤ f i + r + e/8^i + c/2^i) :
    f j + (8/7)*e/8^j + 2*c/2^j ≤ a + j*r + (8/7)*e + 2*c := by
  induction j with
  | zero => simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]; linarith
  | succ j ih =>
    have h := ih (fun i hi => hs i (by omega))
    have hh := hs j (by omega)
    rw [pow_succ, pow_succ]
    push_cast
    simp only [div_mul_eq_div_div, mul_div_assoc] at *
    linarith only [h, hh]

/-- The powers appearing in the small-diameter alternative, before
    replacing T by b. The factor 10 is 10000 / 1000. -/
theorem terminal {m n T b D : ℝ} (hm : 0 < m) (hn1 : 1 ≤ n) (ht : 0 < T)
    (hb : 1 ≤ b) (htb : T ≤ b) (h : m^2*T ≤ 1000^2*b^3)
    (big : 10000^3*b^4 < (m*n)^3) (hd : 0 ≤ D) (hk : D*n^2 ≤ 6400*T^2) :
    (D*n)^3 ≤ 640^3*b^5 ∧ D^3*n^2 ≤ 640^3*b^5 := by
  have hn : 0 < n := by linarith
  have h0 : 0 < b := by linarith
  have h1 : 10^6*T^3 < b*n^6 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1000^6*b^8 by positivity)
    linarith only [mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ big (by positivity) (by decide : 2 ≠ 0))
      (show 0 < T^3 by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3)
        (show 0 ≤ n^6 by positivity)]
  have hh : (D*n)^3 ≤ 640^3*b^5 := by
    by_contra! bad
    have hu := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ bad (by positivity)
      (by decide : 2 ≠ 0)) (show 0 < n^6 by positivity)
    linarith only [hu, mul_lt_mul_of_pos_left h1 (show 0 < b^9 by positivity),
      pow_le_pow_left₀ (by positivity) hk 6,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htb 9)
        (show 0 ≤ T^3 by positivity)]
  refine ⟨hh,?_⟩
  linarith only [hh, mul_le_mul_of_nonneg_left hn1
    (show 0 ≤ D^3*n^2 by positivity)]

theorem finish {b m n T Z : ℝ} (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (hz : Z^3*m = b*T)
    (h : m^2*T ≤ 1000^2*b^3)
    (count : n ≤ n/5 + 40*n/100 + 39*Z) :
    (m*n)^3 ≤ 10000^3*b^4 := by
  have hc : 2*n ≤ 195*Z := by linarith only [count]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 3)
    (show 0 ≤ m^3 by positivity)
  linarith only [hu, congrArg (fun x => m^2*x) hz, mul_le_mul_of_nonneg_left h hb.le,
    show 0 < b^4 by positivity]

#print axioms smallT
#print axioms dyadic
#print axioms finish
#print axioms terminal
end Lumen.One
