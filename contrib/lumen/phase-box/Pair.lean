-- Contributor: Lumen, model GPT-6
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lumen.AliasPair

/-- Cancel D from the difference of the two labels using the
primitivity of the numerator. A and B are Bézout coefficients. -/
theorem cancel (P Q U V D e j A B : ℤ)
    (h : P*V = Q*U) (hq : Q-P = e*D*j) (hb : A*P+B*D = 1) :
    D ∣ V-U := by
  refine ⟨A*e*j*U+B*(V-U), ?_⟩
  linear_combination A*h + A*U*hq - (V-U)*hb

/-- U and V denote twice the nearest labels, so both parities
are included. The hypothesis on the original frequency is only
needed at index 2j. Use t = 300/m, γ = β/e. -/
theorem separate (P Q U V D e j A B : ℤ) (γ t H : ℝ)
    (hd : (0:ℝ) < D) (hh : 0 < H)
    (hq : Q-P = e*D*j) (hb : A*P+B*D = 1)
    (hp1 : |(P:ℝ)| ≤ H) (hp2 : |(Q:ℝ)| ≤ H)
    (hsep : ∀ n : ℤ, t < |2*(j:ℝ)*(e*γ)-n|)
    (h1 : |2*(P:ℝ)*γ-U| < 1/(2*H)) (h2 : |2*(Q:ℝ)*γ-V| < 1/(2*H))
    (h3 : |2*(P:ℝ)*γ-U| < D*t/2) (h4 : |2*(Q:ℝ)*γ-V| < D*t/2) :
    False := by
  have small (x y : ℝ) (hx : |x| ≤ H) (hy : |y| < 1/(2*H)) :
      |x*y| < 1/2 := by
    have hy' := (lt_div_iff₀ (by linarith : 0 < 2*H)).mp hy
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg y)]
  have de : |((P*V-Q*U:ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (P:ℝ)*V-Q*U =
      Q*(2*(P:ℝ)*γ-U)-P*(2*(Q:ℝ)*γ-V) by ring]
    exact lt_of_le_of_lt (abs_sub ..) (by linarith [small _ _ hp1 h2, small _ _ hp2 h1])
  have he : P*V = Q*U := by
    have h : |P*V-Q*U| < (1:ℤ) := by exact_mod_cast de
    obtain ⟨ha, hb'⟩ := abs_lt.mp h
    omega
  obtain ⟨n,hn⟩ := cancel P Q U V D e j A B he hq hb
  have hnr : (V:ℝ)-U = D*(n:ℝ) := by exact_mod_cast hn
  have hqr : (Q:ℝ)-P = (e:ℝ)*D*j := by exact_mod_cast hq
  have ht := mul_lt_mul_of_pos_left (hsep n) hd
  rw [← abs_of_pos hd, ← abs_mul] at ht
  have iden : (D:ℝ)*(2*(j:ℝ)*(e*γ)-n) =
      (2*(Q:ℝ)*γ-V)-(2*(P:ℝ)*γ-U) := by
    linear_combination hnr - 2*γ*hqr
  rw [iden, abs_of_pos hd] at ht
  linarith [abs_sub (2*(Q:ℝ)*γ-V) (2*(P:ℝ)*γ-U)]

#print axioms cancel
#print axioms separate
end Lumen.AliasPair
