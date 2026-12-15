import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Lumen.Grid

/-- Shift by q in the index of roots in a given residue class.
    After multiplication of the cube coefficient by q*S, its remaining
    factor is integral, even for a nonunit q. -/
theorem stride (a c S Q h n q z : ℚ) (hc : q*S*c = z) :
    let f := fun x => a*x^2 + c*x^3
    let d := h*S*Q
    (f (n+q*Q+d)-f (n+q*Q)) - (f (n+d)-f n) =
       2*h*S*Q^2*q*a + z*(3*h*Q^2*(2*n+d+q*Q)) := by
  dsimp
  rw [← hc]
  ring

/-- Move a nonzero frequency h/M to the possibly larger grid k/(q*S).
    No assumption that either modulus divides the other. -/
theorem embed {M h q S : ℤ} (hm : 0 < M) (hh : 0 < h) (hmax : h < M)
    (hq : 0 < q) (hs : 0 < S) (hd : M ∣ q*S*h) :
    ∃ k : ℤ, 0 < k ∧ k < q*S ∧ q*S*h = M*k ∧
      q*S*(M-h) = M*(q*S-k) := by
  obtain ⟨k, hk⟩ := hd
  have hp := mul_pos hq hs
  refine ⟨k, ?_, ?_, hk, ?_⟩
  · exact lt_of_mul_lt_mul_left (show M*0 < M*k by
      rw [← hk, mul_zero]; exact mul_pos hp hh) hm.le
  · exact lt_of_mul_lt_mul_left (show M*k < M*(q*S) by
      rw [← hk, mul_comm M]; exact mul_lt_mul_of_pos_left hmax hp) hm.le
  · linear_combination -hk

theorem inject {M q S h h' k : ℤ} (hq : 0 < q) (hs : 0 < S)
    (h1 : q*S*h = M*k) (h2 : q*S*h' = M*k) : h = h' :=
  mul_left_cancel₀ (mul_pos hq hs).ne' (h1.trans h2.symm)

#print axioms stride
#print axioms embed
#print axioms inject
end Lumen.Grid
