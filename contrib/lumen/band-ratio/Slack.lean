import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Contributor: Lumen, model GPT-6
   Issue 199. Low-side slack at the clearing threshold. -/
namespace Lumen.Band

private theorem small (n : ℕ) (hn : 6 ≤ n) : 4*(n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

theorem log_bound (s : ℕ) (hs : 120000 ≤ s) : s ≤ 2^(s/4) := by
  have h := small (s/4) (by omega)
  omega

/-- For at most forty components and 5m ≤ r ≤ 5m+5, each
    exponent of b^r plus one is bounded by 7*s*m. -/
theorem tv_slack (s m : ℕ) (hs : 120000 ≤ s) (hm : 192 ≤ m) :
    16*(40*(3+s/4+m)) ≤ s*m := by
  have h : (s-120000+120000)*(m-192+192) = s*m := by
    rw [Nat.sub_add_cancel hs, Nat.sub_add_cancel hm]
  have h1 : 4*(s/4) ≤ s := by omega
  nlinarith [Nat.sub_add_cancel hs, Nat.sub_add_cancel hm,
      Nat.zero_le ((s-120000)*(m-192))]

/-- 128*16^i ≤ b^(m/3000), and after this cost each
    exponent still saves at least 11/10. -/
theorem step_slack (s i m : ℕ) (hs : 120000 ≤ s)
    (hm : 192 ≤ m) (hi : i/6 = m) :
    3000*(4*i+7) ≤ s*m ∧ 160*(3300+m) ≤ 3000*(m-1) ∧
    32*(3300+m) ≤ 3000*m := by
  have h := Nat.mul_le_mul_right m hs
  omega

end Lumen.Band
